---------------- MODULE proof_raft_safety ----------------
\* proof_raft_safety.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_cluster_committed

AgreedPrefix(prefix) ==
    \/ prefix = << >>
    \/ \E entry \in ClusterAgreeEntries: \E anchor \in ClusterReplicated(entry.index, entry.term):
           IsPrefix(prefix, SubSeq(log[anchor], 1, entry.index))

\* Every server's committed prefix is backed by some cluster-agreed prefix.
CommittedPrefixInv ==
    \A i \in Server: AgreedPrefix(Committed(i))

\* Every active leader match-index witness comes from a matching successful response.
LeaderMatchResponseInv ==
    \A leader, server \in Server:
        /\ state[leader] = Leader
        /\ matchIndex[leader][server] > 0
        => \E response \in messages:
            /\ response.mtype = AppendEntriesResponse
            /\ response.msuccess
            /\ response.msource = server
            /\ response.mdest = leader
            /\ response.mterm = currentTerm[leader]
            /\ response.mmatchIndex = matchIndex[leader][server]

\* Every entry in a server's current term already carries replica agreement evidence.
CurrentTermReplicaEvidenceInv ==
    \A server \in Server: \A index \in DOMAIN log[server]:
        log[server][index].term = currentTerm[server] =>
            EntryAgreementEvidence(server, index, currentTerm[server])

\* Any successful current-term AppendEntries response to an active leader implies
\* agreement evidence for every current-term leader entry up to its match index.
SuccessfulResponseLowerEvidenceInv ==
    \A leader \in Server: \A response \in messages: \A index \in DOMAIN log[leader]:
        /\ state[leader] = Leader
        /\ response.mtype = AppendEntriesResponse
        /\ response.msuccess
        /\ response.mdest = leader
        /\ response.mterm = currentTerm[leader]
        /\ log[leader][index].term = currentTerm[leader]
        /\ index <= response.mmatchIndex
        => EntryAgreementEvidence(response.msource, index, currentTerm[leader])

\* Any server log entry in a strictly newer term, or at a no-smaller index in the
\* same term, forces the server to replicate the cluster-agreed entry.
EntryContainmentInv ==
    \A entry \in ClusterAgreeEntries: \A server \in Server:
        \A n \in DOMAIN log[server]:
            (entry.term < log[server][n].term \/
             (entry.term = log[server][n].term /\ entry.index <= n)) =>
                server \in ClusterReplicated(entry.index, entry.term)

LogOk(m) ==
    \/ m.mprevLogIndex = 0
    \/ /\ m.mprevLogIndex > 0
       /\ m.mprevLogIndex <= Len(log[m.mdest])
       /\ m.mprevLogTerm = log[m.mdest][m.mprevLogIndex].term

\* Every positive `commitIndex[server]` matches up to `commitIndex[server]` some
\* replica of a cluster-agreed entry whose term is at most `currentTerm[server]`.
CommittedAnchorInv ==
    \A server \in Server:
        commitIndex[server] = 0
        \/ \E entry \in ClusterAgreeEntries:
               /\ commitIndex[server] <= entry.index
               /\ entry.term <= currentTerm[server]
               /\ \E replica \in ClusterReplicated(entry.index, entry.term):
                      Committed(server) = SubSeq(log[replica], 1, commitIndex[server])

\* Every AppendEntries request carrying a positive commit index is backed by a
\* cluster-agreed entry at or past `mcommitIndex` with term at most `mterm`.
AppendCommitCovered(request) ==
    \/ request.mcommitIndex = 0
    \/ \E entry \in ClusterAgreeEntries:
           /\ request.mcommitIndex <= entry.index
           /\ entry.term <= request.mterm
           /\ IF request.mprevLogIndex < entry.index
              THEN request.mentries # << >>
              ELSE request.mprevLogTerm >= entry.term

AppendCommitCoverageInv ==
    \A request \in AppendRequests: AppendCommitCovered(request)

------------------------------------------------------------------------

\* Leader-evidence and entry-containment support.

LEMMA LeaderMatchResponseInit == Init => LeaderMatchResponseInv
    BY ServerStatesDistinct DEF Init, InitServerVars, LeaderMatchResponseInv

LEMMA LeaderMatchResponseNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ LeaderMatchResponseInv
    /\ MessagesMonotonic
    /\ [Next]_vars
    => LeaderMatchResponseInv'
<1> SUFFICES ASSUME ServerVarsTypeOK, LeaderVarsTypeOK, MsgTypeOK, LeaderMatchResponseInv,
                    MessagesMonotonic, [Next]_vars,
                    NEW leader \in Server, NEW server \in Server,
                    state'[leader] = Leader, matchIndex'[leader][server] > 0
             PROVE \E response \in messages':
                /\ response.mtype = AppendEntriesResponse /\ response.msuccess
                /\ response.msource = server /\ response.mdest = leader
                /\ response.mterm = currentTerm'[leader]
                /\ response.mmatchIndex = matchIndex'[leader][server]
    BY DEF LeaderMatchResponseInv
<1>types. /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ matchIndex \in [Server -> [Server -> Nat]]
          /\ messages \subseteq Message
    BY DEF ServerVarsTypeOK, LeaderVarsTypeOK, MsgTypeOK
\* Both match-index resets write zero at their actor, so a positive match
\* at a post-state leader either survives or comes from a response.
<1>oldLeader. state[leader] = Leader
    BY NextNewLeaderShape, <1>types, SMT DEF BecomeLeader
<1>term. currentTerm'[leader] = currentTerm[leader]
    BY <1>oldLeader, NextContinuingLeaderTermShape
<1>retained. CASE matchIndex'[leader][server] = matchIndex[leader][server]
    BY <1>oldLeader, <1>term, <1>retained
    DEF MessagesMonotonic, LeaderMatchResponseInv
<1>changed. CASE matchIndex'[leader][server] # matchIndex[leader][server]
    <2>receives. \E m \in messages:
        /\ m.mtype = AppendEntriesResponse
        /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
        <3>shape. \/ UNCHANGED matchIndex
                  \/ (\E i \in Server: Restart(i) \/ BecomeLeader(i))
                  \/ (\E m \in messages:
                        /\ m.mtype = AppendEntriesResponse
                        /\ HandleAppendEntriesResponse(m.mdest, m.msource, m))
            BY DEF Next, vars, Timeout, ClientRequest, AdvanceCommitIndex,
                AppendEntries, LeaderStepDown, Receive, UpdateTerm, HandleMsg,
                HandleRequestVoteRequest, HandleRequestVoteResponse, HandleAppendEntriesRequest
        <3>reset. \A i \in Server: (Restart(i) \/ BecomeLeader(i)) =>
                    matchIndex'[leader][server] = matchIndex[leader][server]
            BY <1>types, ServerStatesDistinct, SMT DEF Restart, BecomeLeader
        <3> QED BY <1>changed, <3>shape, <3>reset
    <2> PICK m \in messages:
        /\ m.mtype = AppendEntriesResponse
        /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
        BY <2>receives
    <2>fields. m.mdest \in Server /\ m.msource \in Server
        BY MessageFieldsTypeOK, <1>types
    <2> QED BY <1>types, <2>fields, <1>changed, SMT
        DEF HandleAppendEntriesResponse
<1> QED BY <1>retained, <1>changed

LEMMA CurrentTermReplicaEvidenceInit == Init => CurrentTermReplicaEvidenceInv
    BY DEF Init, InitLogVars, CurrentTermReplicaEvidenceInv

LEMMA CurrentTermReplicaEvidenceNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ RequestCommitIndexBound
    /\ LogTermBoundInv
    /\ ActiveLeaderWonInv
    /\ CurrentTermReplicaEvidenceInv
    /\ CurrentTermMonotonic
    /\ MessagesMonotonic
    /\ [Next]_vars
    => CurrentTermReplicaEvidenceInv'
<1> SUFFICES ASSUME ServerVarsTypeOK, LogVarsTypeOK, MsgTypeOK, LogTermBoundInv, RequestCommitIndexBound,
                    ActiveLeaderWonInv, CurrentTermReplicaEvidenceInv,
                    CurrentTermMonotonic, MessagesMonotonic, [Next]_vars,
                    NEW server \in Server, NEW index \in DOMAIN log'[server], NEW term,
                    currentTerm'[server] = term, log'[server][index].term = term
             PROVE EntryAgreementEvidence(server, index, term)'
    BY DEF CurrentTermReplicaEvidenceInv
<1>types. /\ log \in [Server -> Seq(LogEntry)] /\ currentTerm \in [Server -> Nat]
    BY DEF LogVarsTypeOK, ServerVarsTypeOK
<1>old. CASE /\ index \in DOMAIN log[server]
             /\ log'[server][index] = log[server][index]
    <2>bounded. currentTerm'[server] <= currentTerm[server]
        BY <1>old DEF LogTermBoundInv
    <2>termType. term \in Nat
        BY <1>types, <1>old, ElementOfSeq DEF LogEntry
    <2>term. currentTerm'[server] = currentTerm[server]
        BY <1>types, <2>bounded, <2>termType, SMT DEF CurrentTermMonotonic
    <2>evidence. EntryAgreementEvidence(server, index, currentTerm[server])
        BY <1>old, <2>term DEF CurrentTermReplicaEvidenceInv
    <2> QED BY <2>term, <2>evidence
        DEF EntryAgreementEvidence, MessagesMonotonic, Won, Started, VoteFor, Grant
<1>new. CASE ~(/\ index \in DOMAIN log[server]
               /\ log'[server][index] = log[server][index])
    <2>client. CASE \E leader \in Server, value \in Value: ClientRequest(leader, value)
        <3> PICK leader \in Server, value \in Value: ClientRequest(leader, value) BY <2>client
        <3>same. leader = server
            BY <1>types, <1>new DEF ClientRequest
        <3>won. Won(server, currentTerm[server]) BY <3>same DEF ActiveLeaderWonInv, ClientRequest
        <3> QED BY <3>won, NextWonMonotonicShape DEF ClientRequest, EntryAgreementEvidence
    <2>append. CASE \E request \in messages:
        /\ request.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
        <3> PICK request \in messages:
            /\ request.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
            BY <2>append
        <3>fields. /\ request.mdest \in Server /\ request.msource \in Server
                   /\ request.mprevLogIndex \in Nat /\ request.mentries \in Seq(LogEntry)
                   /\ Len(request.mentries) <= 1
            BY MessageFieldsTypeOK
            DEF MsgTypeOK, RequestCommitIndexBound
        <3>changed. /\ log' # log /\ request.mdest = server
            BY <1>types, <1>new, <3>fields DEF HandleAppendEntriesRequest
        <3>shape. /\ request.mprevLogIndex \in 0..Len(log[server])
                  /\ request.mentries # << >> /\ request.mentries[1] \in LogEntry
                  /\ Len(log'[server]) = request.mprevLogIndex + 1
            BY <3>changed, HandleAppendEntriesRequestChangedLogShape
        <3>postLog. log'[server] \in Seq(LogEntry)
            BY <1>types, <3>changed, <3>shape, SubSeqTypeOK, AppendProperties DEF HandleAppendEntriesRequest
        <3>prefix. SubSeq(log'[server], 1, request.mprevLogIndex)
                    = SubSeq(log[server], 1, request.mprevLogIndex)
            BY <3>changed, <3>shape, HandleAppendEntriesRequestLogPrefixShape
        <3>endpoint. index = request.mprevLogIndex + 1
            <4>bound. index \in 1..(request.mprevLogIndex + 1)
                BY <3>postLog, <3>shape, LenProperties
            <4>retained. CASE index <= request.mprevLogIndex
                <5>within. index \in 1..request.mprevLogIndex
                    BY ONLY <4>retained, <4>bound, <3>fields, SMT
                <5>domain. index \in DOMAIN log[server]
                    BY <1>types, <3>shape, <5>within, LenProperties
                <5>same. log'[server][index] = log[server][index]
                    BY <1>types, <3>postLog, <3>shape, <3>prefix, <5>within, EqualSequencePrefixesEntryEqual, SMT
                <5> QED BY <1>new, <5>domain, <5>same
            <4> QED BY <3>fields, <4>bound, <4>retained, SMT
        <3>single. Len(request.mentries) = 1
            BY <3>fields, <3>shape, EmptySeq, LenProperties, SMT
        <3>response. [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[server],
                      msuccess |-> TRUE, mmatchIndex |-> index,
                      msource |-> server, mdest |-> request.msource] \in messages'
            BY <1>types, <3>fields, <3>changed, <3>endpoint, <3>single
            DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages
        <3> QED BY <3>response DEF HandleAppendEntriesRequest, EntryAgreementEvidence
    <2>unchanged. CASE log' = log
        BY <1>new, <2>unchanged
    <2> QED BY <2>client, <2>append, <2>unchanged, NextLogChangeShape
<1> QED BY <1>old, <1>new

LEMMA SuccessfulResponseLowerEvidenceInit == Init => SuccessfulResponseLowerEvidenceInv
    BY DEF Init, SuccessfulResponseLowerEvidenceInv

LEMMA SuccessfulResponseLowerEvidenceNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ RequestIndexBound
    /\ ResponseIndexBound
    /\ RequestCommitIndexBound
    /\ LogTermBoundInv
    /\ CandidateCurrentTermFree
    /\ LogTermsMonotonic
    /\ ActiveAppendRequestSnapshotInv
    /\ SameTermEntryIntervalsInv
    /\ CurrentTermReplicaEvidenceInv
    /\ SuccessfulResponseLowerEvidenceInv
    /\ MessagesMonotonic
    /\ [Next]_vars
    => SuccessfulResponseLowerEvidenceInv'
<1> SUFFICES ASSUME ServerVarsTypeOK, LogVarsTypeOK, MsgTypeOK,
                    LogTermBoundInv, RequestIndexBound, ResponseIndexBound, RequestCommitIndexBound,
                    CandidateCurrentTermFree, LogTermsMonotonic,
                    ActiveAppendRequestSnapshotInv,
                    SameTermEntryIntervalsInv, CurrentTermReplicaEvidenceInv,
                    SuccessfulResponseLowerEvidenceInv, MessagesMonotonic, [Next]_vars,
                    NEW leader \in Server, NEW response \in messages',
                    NEW index \in DOMAIN log'[leader], NEW term,
                    state'[leader] = Leader, currentTerm'[leader] = term,
                    response.mtype = AppendEntriesResponse, response.msuccess,
                    response.mdest = leader, response.mterm = term,
                    log'[leader][index].term = term, index <= response.mmatchIndex
             PROVE EntryAgreementEvidence(response.msource, index, term)'
    BY DEF SuccessfulResponseLowerEvidenceInv
<1>types. /\ log \in [Server -> Seq(LogEntry)] /\ state \in [Server -> {Follower, Candidate, Leader}]
          /\ currentTerm \in [Server -> Nat]
    BY DEF LogVarsTypeOK, ServerVarsTypeOK
<1>oldLeader. state[leader] = Leader
    <2>election. state[leader] # Leader => BecomeLeader(leader)
        BY NextNewLeaderShape
    <2> QED BY <1>types, <2>election, SMT DEF CandidateCurrentTermFree, BecomeLeader
<1>retains. /\ currentTerm[leader] = term
            /\ \A k \in DOMAIN log[leader]: log'[leader][k] = log[leader][k]
    BY <1>types, <1>oldLeader, NextContinuingLeaderLogShape,
        ClientLogEntryTypeOK, AppendProperties, LenProperties, SMT
<1>postLog. log'[leader] \in Seq(LogEntry)
    <2>client. CASE \E s \in Server, v \in Value: ClientRequest(s, v)
        BY <2>client, <1>types, ClientLogEntryTypeOK, AppendProperties DEF ClientRequest
    <2>append. CASE \E m \in messages: m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        BY <2>append, <1>types, <1>oldLeader, MessageFieldsTypeOK, SMT DEF MsgTypeOK, HandleAppendEntriesRequest
    <2>unchanged. CASE log' = log
        BY <2>unchanged, <1>types
    <2> QED BY <2>client, <2>append, <2>unchanged, NextLogChangeShape
<1>indexType. index \in Nat /\ index > 0 /\ term \in Nat
    BY <1>postLog, <1>types, <1>retains, LenProperties
<1>old. CASE response \in messages
    <2>matchType. response.mmatchIndex \in Nat
        BY <1>old, MessageFieldsTypeOK DEF MsgTypeOK
    <2>bound. response.mmatchIndex <= Len(log[leader])
        BY <1>old, <1>oldLeader, <1>retains DEF ResponseIndexBound
    <2>domain. index \in DOMAIN log[leader]
        BY <1>types, <1>indexType, <2>matchType, <2>bound, LenProperties, SMT
    <2>evidence. EntryAgreementEvidence(response.msource, index, term)
        BY <1>old, <1>oldLeader, <1>retains, <2>domain
        DEF SuccessfulResponseLowerEvidenceInv
    <2> QED BY <2>evidence
        DEF EntryAgreementEvidence, MessagesMonotonic, Won, Started, VoteFor, Grant
<1>new. CASE response \notin messages
    <2> PICK request \in AppendRequests:
        /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
        /\ response.mdest = request.msource /\ response.mterm = request.mterm
        BY <1>new, NextNewSuccessfulAppendResponseShape
    <2>fields. /\ request.mdest \in Server /\ request.msource \in Server
               /\ request.mprevLogIndex \in Nat /\ request.mentries \in Seq(LogEntry)
               /\ Len(request.mentries) \in 0..1
        BY MessageFieldsTypeOK, LenProperties, SMT DEF AppendRequests, MsgTypeOK, RequestCommitIndexBound
    <2>sent. response = [mtype |-> AppendEntriesResponse,
                         mterm |-> currentTerm[request.mdest], msuccess |-> TRUE,
                         mmatchIndex |-> request.mprevLogIndex + Len(request.mentries),
                         msource |-> request.mdest, mdest |-> request.msource]
        BY <1>new, <2>fields DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages
    <2>exact. CASE index = response.mmatchIndex
        BY <2>sent, <2>exact DEF EntryAgreementEvidence
    <2>strict. CASE index < response.mmatchIndex
        <3>accepted. /\ log'[leader] = log[leader]
                     /\ currentTerm[request.mdest] = term
                     /\ request.mprevLogIndex \in 0..Len(log[request.mdest])
                     /\ (request.mprevLogIndex > 0 =>
                            log[request.mdest][request.mprevLogIndex].term = request.mprevLogTerm)
            BY <1>types, <1>oldLeader, <1>new, <2>fields, <2>sent, SMT
            DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages
        <3>leaderBounds. /\ index <= request.mprevLogIndex /\ request.mprevLogIndex > 0
                         /\ index \in DOMAIN log[leader]
                         /\ request.mprevLogIndex \in DOMAIN log[leader]
                         /\ request.mprevLogIndex \in DOMAIN log[request.mdest]
            <4>prevLeq. request.mprevLogIndex + Len(request.mentries) <= Len(log[leader])
                BY <1>oldLeader, <1>retains, <2>sent, <3>accepted DEF RequestIndexBound, AppendRequests
            <4> QED BY <1>types, <1>indexType, <2>fields, <2>sent, <2>strict, <3>accepted, <4>prevLeq, LenProperties, SMT
        <3>prevTerm. log[request.mdest][request.mprevLogIndex].term = term
            <4>snap. log[leader][request.mprevLogIndex].term = request.mprevLogTerm
                BY <1>oldLeader, <1>retains, <2>sent, <3>leaderBounds DEF ActiveAppendRequestSnapshotInv
            <4>ordered. log[leader][index].term <= log[leader][request.mprevLogIndex].term
                BY <3>leaderBounds DEF LogTermsMonotonic, OrderedLogTerms
            <4>bounded. log[leader][request.mprevLogIndex].term <= term
                BY <1>retains, <3>leaderBounds DEF LogTermBoundInv
            <4>termType. log[leader][request.mprevLogIndex].term \in Nat
                BY <1>types, <3>leaderBounds, ElementOfSeq DEF LogEntry
            <4> QED BY <1>indexType, <3>accepted, <3>leaderBounds, <4>snap, <4>ordered, <4>bounded, <4>termType, SMT
        <3>lowReplica. /\ index \in DOMAIN log[request.mdest]
                       /\ log[request.mdest][index].term = term
            BY <2>fields, <3>accepted, <3>leaderBounds, <3>prevTerm DEF SameTermEntryIntervalsInv
        <3>preEv. EntryAgreementEvidence(response.msource, index, term)
            BY <2>fields, <2>sent, <3>accepted, <3>lowReplica DEF CurrentTermReplicaEvidenceInv
        <3> QED BY <3>preEv
            DEF EntryAgreementEvidence, MessagesMonotonic, Won, Started, VoteFor, Grant
    <2> QED BY <1>indexType, <2>fields, <2>sent, <2>exact, <2>strict, SMT
<1> QED BY <1>old, <1>new

LEMMA CandidatePrefixStructureImpliesEntryContainment ==
    /\ CandidateNewerLogPrefixesInv
    /\ SameTermEntryIntervalsInv
    => EntryContainmentInv
<1> SUFFICES ASSUME CandidateNewerLogPrefixesInv, SameTermEntryIntervalsInv,
                    NEW entry \in ClusterAgreeEntries, NEW server \in Server,
                    NEW n \in DOMAIN log[server],
                    entry.term < log[server][n].term \/
                    (entry.term = log[server][n].term /\ entry.index <= n)
             PROVE server \in ClusterReplicated(entry.index, entry.term)
    BY DEF EntryContainmentInv
<1> PICK source \in Server:
        \E k \in DOMAIN log[source]:
            entry = [index |-> k, term |-> log[source][k].term]
    BY DEF ClusterAgreeEntries, ClusterEntries
<1> PICK k \in DOMAIN log[source]:
        entry = [index |-> k, term |-> log[source][k].term]
    OBVIOUS
<1>newer. CASE entry.term < log[server][n].term
    <2>key. entry \in HistoricalEntryKeys
        BY DEF HistoricalEntryKeys, HistoricalEntryEdges, LogEntryEdge
    <2>subset. ClusterAgree(entry.index, entry.term) \subseteq ClusterMightAgree(entry.index, entry.term)
        BY DEF ClusterAgree, ClusterReplicated, ClusterMightAgree, EntryAgreementEvidence
    <2>cand. entry \in ClusterAgreeCandidateEntries
        BY <2>key, <2>subset, SMT
        DEF Blocking, ClusterAgreeEntries, ClusterAgreeCandidateEntries, ClusterMightAgree
    <2> QED BY <1>newer, <2>cand DEF CandidateNewerLogPrefixesInv, LogHasTermAt, ClusterReplicated
<1>same. CASE entry.term = log[server][n].term /\ entry.index <= n
    BY <1>same, SMT DEF SameTermEntryIntervalsInv, ClusterReplicated
<1> QED BY <1>newer, <1>same

LEMMA CommittedAnchorInductionInit ==
    Init => CommitIndexBound /\ CommittedAnchorInv /\ AppendCommitCoverageInv
    BY LenProperties, SMT
    DEF Init, InitLogVars, CommitIndexBound, CommittedAnchorInv, AppendCommitCoverageInv,
        AppendCommitCovered, AppendRequests

LEMMA CommittedAnchorInductionNext ==
    /\ LogVarsTypeOK /\ LogVarsTypeOK'
    /\ MsgTypeOK /\ MsgTypeOK'
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LeaderVarsTypeOK
    /\ NextIndexBound
    /\ CommitIndexBound
    /\ RequestCommitIndexBound
    /\ LogTermsMonotonic
    /\ CandidateEntryEvidenceRetainedInv
    /\ LeaderClusterAgreeInv
    /\ ClusterAgreeAppendInv
    /\ CurrentTermReplicaEvidenceInv
    /\ LeaderMatchResponseInv
    /\ SuccessfulResponseLowerEvidenceInv
    /\ LogMatchingInv /\ LogMatchingInv'
    /\ EntryContainmentInv
    /\ CommittedAnchorInv
    /\ AppendCommitCoverageInv
    /\ StableCandidateReplicaPrefixes
    /\ CurrentTermMonotonic
    /\ MessagesMonotonic
    /\ [Next]_vars
    => CommitIndexBound' /\ CommittedAnchorInv' /\ AppendCommitCoverageInv'
<1> SUFFICES ASSUME ServerVarsTypeOK, LeaderVarsTypeOK, LogVarsTypeOK, MsgTypeOK,
                    NextIndexBound, RequestCommitIndexBound, LogTermsMonotonic,
                    CandidateEntryEvidenceRetainedInv,
                    LeaderClusterAgreeInv, ClusterAgreeAppendInv,
                    CurrentTermReplicaEvidenceInv, LeaderMatchResponseInv, SuccessfulResponseLowerEvidenceInv,
                    LogMatchingInv, EntryContainmentInv,
                    ServerVarsTypeOK', LogVarsTypeOK', MsgTypeOK', LogMatchingInv',
                    StableCandidateReplicaPrefixes,
                    CommitIndexBound, CommittedAnchorInv, AppendCommitCoverageInv,
                    CurrentTermMonotonic, MessagesMonotonic, [Next]_vars
             PROVE CommitIndexBound' /\ CommittedAnchorInv' /\ AppendCommitCoverageInv'
    BY SMT
<1>base. /\ log \in [Server -> Seq(LogEntry)] /\ log' \in [Server -> Seq(LogEntry)]
         /\ commitIndex \in [Server -> Nat] /\ commitIndex' \in [Server -> Nat]
         /\ currentTerm \in [Server -> Nat] /\ currentTerm' \in [Server -> Nat]
    BY DEF LogVarsTypeOK, ServerVarsTypeOK
<1>replicasKeep.
    ASSUME
        NEW entry \in ClusterAgreeEntries,
        NEW r \in ClusterReplicated(entry.index, entry.term)
    PROVE /\ r \in ClusterReplicated(entry.index, entry.term)'
          /\ entry.index \in DOMAIN log'[r]
          /\ SubSeq(log'[r], 1, entry.index) = SubSeq(log[r], 1, entry.index)
    <2> USE <1>replicasKeep
    <2>candidate. entry \in ClusterAgreeCandidateEntries
        BY ClusterAgreeEntriesAreCandidateEntries
    <2>prefix. /\ entry.index \in DOMAIN log'[r]
               /\ SubSeq(log'[r], 1, entry.index) = SubSeq(log[r], 1, entry.index)
        BY <2>candidate DEF StableCandidateReplicaPrefixes
    <2>bounds. /\ r \in Server /\ entry.index \in 1..entry.index
               /\ entry.index <= Len(log[r]) /\ entry.index <= Len(log'[r])
        BY <1>base, <2>prefix, LenProperties, SMT DEF ClusterReplicated
    <2>same. log'[r][entry.index] = log[r][entry.index]
        BY <1>base, <2>prefix, <2>bounds, EqualSequencePrefixesEntryEqual
    <2> QED BY <2>prefix, <2>same DEF ClusterReplicated
<1>entriesGrow.
    ASSUME NEW entry \in ClusterAgreeEntries
    PROVE entry \in ClusterAgreeEntries'
    BY ClusterAgreePrefixesAndMessagesPreserveEntries DEF StableClusterAgreeEntries
<1>entryTypes.
    ASSUME NEW entry \in ClusterAgreeEntries
    PROVE entry.index \in Nat \ {0} /\ entry.term \in Nat
    <2> USE <1>entryTypes
    <2> PICK s \in Server: \E k \in DOMAIN log[s]: entry = [index |-> k, term |-> log[s][k].term]
        BY DEF ClusterAgreeEntries, ClusterEntries
    <2> QED BY <1>base, LenProperties, ElementOfSeq, SMT DEF LogEntry
<1>requests.
    ASSUME NEW request \in AppendRequests'
    PROVE AppendCommitCovered(request)'
    <2> USE <1>requests
    <2>zero. CASE request.mcommitIndex = 0
        BY <2>zero DEF AppendCommitCovered
    <2>old. CASE request \in AppendRequests
        BY <2>old, <1>entriesGrow DEF AppendCommitCoverageInv, AppendCommitCovered
    <2>new. CASE request.mcommitIndex # 0 /\ request \notin AppendRequests
        <3>send. /\ request.msource \in Server /\ request.mdest \in Server
                  /\ AppendEntries(request.msource, request.mdest)
                  /\ request = AppendEntriesMessage(request.msource, request.mdest)
            BY <1>base, <2>new, NextNewAppendRequestShape, MessageFieldsTypeOK
               DEF AppendRequests, MsgTypeOK
        <3> USE <3>send
        <3>bounds. /\ nextIndex[request.msource][request.mdest] \in 1..(Len(log[request.msource]) + 1)
                   /\ request.mprevLogIndex = nextIndex[request.msource][request.mdest] - 1
                   /\ request.mprevLogIndex \in 0..Len(log[request.msource])
                   /\ request.mcommitIndex \in 1..commitIndex[request.msource]
                   /\ commitIndex[request.msource] \in 1..Len(log[request.msource])
                   /\ request.mterm = currentTerm[request.msource] /\ state[request.msource] = Leader
            <4>last. AppendEntriesLastEntry(request.msource, request.mdest) \in Nat
                BY <1>base, AppendEntriesLastEntryTypeOK
            <4>commitBound. request.mcommitIndex \in Nat /\ request.mcommitIndex <= commitIndex[request.msource]
                <5>minimum. /\ Min({commitIndex[request.msource], AppendEntriesLastEntry(request.msource, request.mdest)}) \in Nat
                            /\ Min({commitIndex[request.msource], AppendEntriesLastEntry(request.msource, request.mdest)}) <= commitIndex[request.msource]
                    BY <1>base, <4>last, MinTypeOK
                <5> QED BY <5>minimum DEF AppendEntriesMessage
            <4>index. /\ request.msource \in Server /\ state[request.msource] = Leader
                      /\ nextIndex[request.msource][request.mdest] \in Nat
                      /\ nextIndex[request.msource][request.mdest] \in 1..(Len(log[request.msource]) + 1)
                BY ONLY LogVarsTypeOK, LeaderVarsTypeOK, NextIndexBound,
                    AppendEntries(request.msource, request.mdest), request.msource \in Server, request.mdest \in Server,
                    LenProperties, SMT
                DEF LogVarsTypeOK, LeaderVarsTypeOK, NextIndexBound, AppendEntries
            <4>header. /\ request.mprevLogIndex = nextIndex[request.msource][request.mdest] - 1
                       /\ request.mterm = currentTerm[request.msource]
                BY DEF AppendEntriesMessage
            <4> QED BY ONLY <1>base, <2>new, <4>commitBound, <4>index, <4>header,
                CommitIndexBound, LenProperties, SMT DEF CommitIndexBound
        <3> PICK entry \in ClusterAgreeEntries:
                /\ commitIndex[request.msource] <= entry.index
                /\ entry.term <= currentTerm[request.msource]
            BY <3>bounds, SMT DEF CommittedAnchorInv
        <3>leaderHas. /\ entry.index \in DOMAIN log[request.msource]
                      /\ entry.index \in 1..Len(log[request.msource])
                      /\ log[request.msource][entry.index].term = entry.term
                      /\ request.mcommitIndex <= entry.index
            BY <1>base, <1>entryTypes, <3>bounds, LenProperties, SMT DEF LeaderClusterAgreeInv
        <3>fields. IF request.mprevLogIndex < entry.index
                   THEN request.mentries # << >>
                   ELSE request.mprevLogTerm >= entry.term
            <4>before. CASE request.mprevLogIndex < entry.index
                <5>source. log[request.msource] \in Seq(LogEntry)
                    BY ONLY <1>base, <3>send, Zenon
                <5>scalars. /\ nextIndex[request.msource][request.mdest] \in 1..(Len(log[request.msource]) + 1)
                             /\ Len(log[request.msource]) \in Nat
                             /\ request.mprevLogIndex = nextIndex[request.msource][request.mdest] - 1
                             /\ request.mprevLogIndex < entry.index
                             /\ entry.index \in 1..Len(log[request.msource])
                    BY ONLY <3>bounds, <3>leaderHas, <4>before, <5>source, LenProperties, Zenon
                <5>indexBounds. nextIndex[request.msource][request.mdest] \in 1..Len(log[request.msource])
                    BY ONLY <5>scalars, SMT
                <5>idx. /\ nextIndex[request.msource][request.mdest] \in 1..Len(log[request.msource])
                        /\ nextIndex[request.msource][request.mdest] \in DOMAIN log[request.msource]
                    BY ONLY <5>source, <5>indexBounds, LenProperties, SMT
                <5>last. AppendEntriesLastEntry(request.msource, request.mdest) =
                             nextIndex[request.msource][request.mdest]
                    BY ONLY <5>scalars, <5>indexBounds, SMT
                    DEF AppendEntriesLastEntry, Min
                <5>slice. AppendEntriesEntries(request.msource, request.mdest) =
                             SubSeq(log[request.msource], nextIndex[request.msource][request.mdest], nextIndex[request.msource][request.mdest])
                    BY ONLY <5>last DEF AppendEntriesEntries
                <5>len. Len(AppendEntriesEntries(request.msource, request.mdest)) = 1
                    BY <1>base, <5>idx, <5>slice, ElementOfSeq, SubSeqProperties, SMT
                <5> QED BY <4>before, <5>len, EmptySeq, SMT DEF AppendEntriesMessage
            <4>after. CASE entry.index <= request.mprevLogIndex
                <5>prevDom. request.mprevLogIndex \in DOMAIN log[request.msource]
                    BY <1>base, <3>bounds, <3>leaderHas, <4>after, LenProperties, SMT
                <5>header. request.mprevLogTerm = log[request.msource][request.mprevLogIndex].term
                    BY <1>base, <3>bounds, <3>leaderHas, <4>after, AppendEntriesSenderSnapshot, SMT
                <5> QED BY <1>entryTypes, <3>bounds, <3>leaderHas, <4>after, <5>prevDom, <5>header, SMT
                    DEF LogTermsMonotonic, OrderedLogTerms
            <4> QED BY <1>entryTypes, <3>bounds, <4>before, <4>after, SMT
        <3> QED BY <1>entriesGrow, <3>bounds, <3>leaderHas, <3>fields
            DEF AppendCommitCovered
    <2> QED BY <2>zero, <2>old, <2>new
<1>retained.
    ASSUME NEW server \in Server, commitIndex[server] > 0
    PROVE /\ commitIndex[server] <= Len(log'[server])
          /\ \E entry \in ClusterAgreeEntries:
                 /\ commitIndex[server] <= entry.index
                 /\ entry.term <= currentTerm[server]
                 /\ \E replica \in ClusterReplicated(entry.index, entry.term)':
                        SubSeq(log'[server], 1, commitIndex[server])
                            = SubSeq(log'[replica], 1, commitIndex[server])
    <2> USE <1>retained
    <2> PICK entry \in ClusterAgreeEntries:
            /\ commitIndex[server] <= entry.index
            /\ entry.term <= currentTerm[server]
            /\ \E replica \in ClusterReplicated(entry.index, entry.term):
                   SubSeq(log[server], 1, commitIndex[server])
                       = SubSeq(log[replica], 1, commitIndex[server])
        BY <1>base, SMT DEF CommittedAnchorInv, Committed
    <2> PICK replica \in ClusterReplicated(entry.index, entry.term):
            SubSeq(log[server], 1, commitIndex[server])
                = SubSeq(log[replica], 1, commitIndex[server])
        OBVIOUS
    <2>shared. /\ replica \in Server /\ log[replica] \in Seq(LogEntry) /\ log'[replica] \in Seq(LogEntry)
               /\ commitIndex[server] \in 1..Len(log[server])
               /\ entry.index \in 1..Len(log[replica]) /\ entry.index \in 1..Len(log'[replica])
               /\ replica \in ClusterReplicated(entry.index, entry.term)'
               /\ SubSeq(log'[replica], 1, commitIndex[server]) = SubSeq(log[replica], 1, commitIndex[server])
        <3>repKept. /\ replica \in ClusterReplicated(entry.index, entry.term)'
                    /\ entry.index \in DOMAIN log'[replica]
                    /\ SubSeq(log'[replica], 1, entry.index) = SubSeq(log[replica], 1, entry.index)
            BY <1>replicasKeep
        <3>bounds. /\ replica \in Server /\ log[replica] \in Seq(LogEntry) /\ log'[replica] \in Seq(LogEntry)
                   /\ commitIndex[server] \in 1..Len(log[server])
                   /\ entry.index \in 1..Len(log[replica]) /\ entry.index \in 1..Len(log'[replica])
            BY <1>base, <1>entryTypes, <3>repKept, LenProperties, SMT DEF CommitIndexBound, ClusterReplicated
        <3>repShort. SubSeq(log'[replica], 1, commitIndex[server]) = SubSeq(log[replica], 1, commitIndex[server])
            BY <3>repKept, <3>bounds, EqualSequencePrefixesShorten, SMT
        <3> QED BY <3>repKept, <3>bounds, <3>repShort
    <2>serverKept. /\ commitIndex[server] <= Len(log'[server])
                   /\ SubSeq(log'[server], 1, commitIndex[server]) = SubSeq(log[server], 1, commitIndex[server])
        <3>unchanged. CASE log'[server] = log[server]
            BY <3>unchanged, <2>shared
        <3>client. CASE \E actor \in Server, value \in Value: ClientRequest(actor, value) /\ actor = server
            <4> PICK actor \in Server, value \in Value: ClientRequest(actor, value) /\ actor = server BY <3>client
            <4>newEntry. [term |-> currentTerm[server], value |-> value] \in LogEntry
                BY <1>base DEF LogEntry
            <4> QED BY <1>base, <2>shared, <4>newEntry, AppendProperties, AppendRetainsSequencePrefix, LenProperties, SMT
                DEF ClientRequest
        <3>append. CASE \E request \in messages:
                          /\ request.mtype = AppendEntriesRequest
                          /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                          /\ request.mdest = server /\ log'[server] # log[server]
            <4> PICK request \in messages:
                    /\ request.mtype = AppendEntriesRequest
                    /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                    /\ request.mdest = server /\ log'[server] # log[server]
                BY <3>append
            <4>shape. /\ request.mprevLogIndex \in 0..Len(log[server])
                      /\ request.mentries # << >> /\ request.mentries[1] \in LogEntry
                      /\ Len(log'[server]) = request.mprevLogIndex + 1
                      /\ SubSeq(log'[server], 1, request.mprevLogIndex) = SubSeq(log[server], 1, request.mprevLogIndex)
                BY <1>base, HandleAppendEntriesRequestChangedLogShape, HandleAppendEntriesRequestLogPrefixShape, SMT
                DEF HandleAppendEntriesRequest
            <4>cut. commitIndex[server] <= request.mprevLogIndex
                <5> SUFFICES ASSUME request.mprevLogIndex < commitIndex[server]
                             PROVE FALSE
                    BY <2>shared, <4>shape, SMT
                <5>mterm. request.mterm = currentTerm[server]
                    BY <1>base, SMT DEF HandleAppendEntriesRequest
                <5>idx. /\ request.mprevLogIndex + 1 \in 1..commitIndex[server]
                        /\ request.mprevLogIndex + 1 \in 1..entry.index
                        /\ request.mprevLogIndex < entry.index
                    BY <2>shared, <4>shape, MessageFieldsTypeOK, SMT DEF MsgTypeOK
                <5>compat. AppendRequestPrefixCompatible(request, log[replica], entry.index)
                    BY <5>mterm DEF ClusterAgreeAppendInv, AppendRequests
                <5>repMatch. request.mentries[1].term = log[replica][request.mprevLogIndex + 1].term
                    BY <4>shape, <5>idx, <5>compat DEF AppendRequestPrefixCompatible
                <5>prefixTypes. /\ log[server] \in Seq(LogEntry) /\ log[replica] \in Seq(LogEntry)
                                 /\ commitIndex[server] \in Nat
                                 /\ commitIndex[server] <= Len(log[server])
                                 /\ commitIndex[server] <= Len(log[replica])
                    BY ONLY <1>base, <2>shared, server \in Server,
                        commitIndex[server] <= entry.index, SMT
                <5>srvMatch. log[replica][request.mprevLogIndex + 1] = log[server][request.mprevLogIndex + 1]
                    BY ONLY <5>prefixTypes, <5>idx,
                        SubSeq(log[server], 1, commitIndex[server]) = SubSeq(log[replica], 1, commitIndex[server]),
                        EqualSequencePrefixesEntryEqual, SMT
                <5> QED BY <1>base, <2>shared, <4>shape, <5>idx, <5>repMatch, <5>srvMatch,
                           MessageFieldsTypeOK, LenProperties, SMT
                    DEF HandleAppendEntriesRequest, MsgTypeOK
            <4> QED BY <1>base, <2>shared, <4>shape, <4>cut, EqualSequencePrefixesShorten, SMT
        <3> QED BY <1>base, <3>unchanged, <3>client, <3>append, NextLogChangeShape, MessageFieldsTypeOK, SMT
            DEF ClientRequest, HandleAppendEntriesRequest, MsgTypeOK
    <2> QED BY <2>shared, <2>serverKept
<1>servers. \A server \in Server:
                /\ commitIndex'[server] <= Len(log'[server])
                /\ (commitIndex'[server] = 0
                    \/ \E entry \in ClusterAgreeEntries':
                           /\ commitIndex'[server] <= entry.index
                           /\ entry.term <= currentTerm'[server]
                           /\ \E replica \in ClusterReplicated(entry.index, entry.term)':
                                  Committed(server)' = SubSeq(log'[replica], 1, commitIndex'[server]))
    <2> SUFFICES ASSUME NEW server \in Server
                 PROVE /\ commitIndex'[server] <= Len(log'[server])
                       /\ (commitIndex'[server] = 0
                           \/ \E entry \in ClusterAgreeEntries':
                                  /\ commitIndex'[server] <= entry.index
                                  /\ entry.term <= currentTerm'[server]
                                  /\ \E replica \in ClusterReplicated(entry.index, entry.term)':
                                         Committed(server)' = SubSeq(log'[replica], 1, commitIndex'[server]))
        OBVIOUS
    <2>zero. CASE commitIndex'[server] = 0
        BY <1>base, <2>zero, LenProperties, SMT
    <2>unchanged. CASE commitIndex'[server] = commitIndex[server] /\ commitIndex'[server] # 0
        <3>positive. commitIndex[server] > 0 BY <1>base, <2>unchanged, SMT
        <3> PICK entry \in ClusterAgreeEntries:
                /\ commitIndex[server] <= entry.index
                /\ entry.term <= currentTerm[server]
                /\ \E replica \in ClusterReplicated(entry.index, entry.term)':
                       SubSeq(log'[server], 1, commitIndex[server])
                           = SubSeq(log'[replica], 1, commitIndex[server])
            BY <1>retained, <3>positive
        <3>terms. currentTerm[server] <= currentTerm'[server]
            BY DEF CurrentTermMonotonic
        <3> QED BY <1>base, <1>entryTypes, <1>entriesGrow, <1>retained, <2>unchanged, <3>positive, <3>terms, SMT
            DEF Committed
    <2>changed. CASE commitIndex'[server] # commitIndex[server] /\ commitIndex'[server] # 0
        <3>shape. \/ AdvanceCommitIndex(server)
                  \/ \E request \in AppendRequests:
                         /\ request.mdest = server
                         /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                         /\ request.mterm = currentTerm[server]
                         /\ state[server] # Leader /\ LogOk(request)
            <4>nonreceive. CASE ~(\E request \in messages: Receive(request))
                BY <1>base, <2>changed, <4>nonreceive, SMT
                DEF Next, vars, Restart, Timeout, BecomeLeader, ClientRequest,
                    AdvanceCommitIndex, AppendEntries, LeaderStepDown
            <4>receive. CASE \E request \in messages: Receive(request)
                <5> PICK request \in messages: Receive(request) BY <4>receive
                <5>fields. request.msource \in Server /\ request.mdest \in Server
                    BY MessageFieldsTypeOK DEF MsgTypeOK
                <5>kind. request.mtype = AppendEntriesRequest
                    BY <1>base, <2>changed, <5>fields, MessageTypesDistinct, SMT
                    DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                        HandleRequestVoteResponse, HandleAppendEntriesResponse, HandleAppendEntriesRequest
                <5>termType. request.mterm \in Nat /\ request.mprevLogIndex \in Nat
                    BY <5>kind, MessageFieldsTypeOK DEF MsgTypeOK
                <5>handled. HandleAppendEntriesRequest(request.mdest, request.msource, request)
                    BY <2>changed, <5>kind, MessageTypesDistinct, SMT DEF Receive, UpdateTerm, HandleMsg
                <5>destination. request.mdest = server
                    BY <1>base, <2>changed, <5>fields, <5>handled, SMT DEF HandleAppendEntriesRequest
                <5> QED BY <1>base, <2>changed, <5>fields, <5>kind, <5>termType, <5>handled, <5>destination, LenProperties, SMT
                    DEF HandleAppendEntriesRequest, LogOk, AppendRequests
            <4> QED BY <4>nonreceive, <4>receive
        <3>leader. CASE AdvanceCommitIndex(server)
            <4>chosen. /\ AgreeIndexes(server) # {}
                       /\ Max(AgreeIndexes(server)) \in AgreeIndexes(server)
                       /\ log[server][Max(AgreeIndexes(server))].term = currentTerm[server]
                       /\ commitIndex'[server] = Max(AgreeIndexes(server))
                       /\ state[server] = Leader /\ log' = log /\ currentTerm' = currentTerm
                <5>nonempty. AgreeIndexes(server) # {}
                    BY <1>base, <2>changed, <3>leader, SMT DEF AdvanceCommitIndex, NewCommitIndex
                <5>bounded. AgreeIndexes(server) \in SUBSET (0..Len(log[server]))
                    BY <1>base, SMT DEF AgreeIndexes
                <5>maximum. Max(AgreeIndexes(server)) \in AgreeIndexes(server)
                    BY <1>base, <5>nonempty, <5>bounded, MaxOfBoundedNatSet, LenProperties, SMT
                <5> QED BY <1>base, <2>changed, <3>leader, <5>nonempty, <5>maximum, SMT
                    DEF AdvanceCommitIndex, NewCommitIndex
            <4> PICK index \in Nat, term \in Nat:
                    /\ index = commitIndex'[server] /\ index = Max(AgreeIndexes(server))
                    /\ term = currentTerm[server]
                BY <1>base, <4>chosen
            <4> DEFINE entry == [index |-> index, term |-> term]
            <4>quorum. Agree(server, index) \in Quorum
                BY <4>chosen DEF AgreeIndexes
            <4>bounds. /\ index \in 1..Len(log[server]) /\ index \in DOMAIN log[server]
                       /\ index > 0
                BY <1>base, <4>chosen, LenProperties, SMT DEF AgreeIndexes
            <4>acknowledged.ASSUME NEW replica \in Agree(server, index)
                            PROVE EntryAgreementEvidence(replica, index, term)
                <5> USE <4>acknowledged
                <5>leaderCase. CASE replica = server
                    BY <4>bounds, <4>chosen, <5>leaderCase DEF CurrentTermReplicaEvidenceInv
                <5>followerCase. CASE replica # server
                    <6>matched. /\ replica \in Server /\ index <= matchIndex[server][replica]
                                /\ matchIndex[server][replica] > 0
                        BY <4>bounds, <5>followerCase, SMT DEF Agree, LeaderVarsTypeOK
                    <6> PICK response \in messages:
                        /\ response.mtype = AppendEntriesResponse /\ response.msuccess
                        /\ response.msource = replica /\ response.mdest = server
                        /\ response.mterm = term /\ response.mmatchIndex = matchIndex[server][replica]
                        BY <4>chosen, <6>matched DEF LeaderMatchResponseInv
                    <6> QED BY <4>chosen, <4>bounds, <6>matched DEF SuccessfulResponseLowerEvidenceInv
                <5> QED BY <5>leaderCase, <5>followerCase
            <4>candidate. entry \in ClusterAgreeCandidateEntries
                <5>key. entry \in HistoricalEntryKeys
                    BY <4>bounds, <4>chosen DEF entry, HistoricalEntryKeys, HistoricalEntryEdges, LogEntryEdge
                <5>blocking. Blocking(ClusterMightAgree(index, term))
                    BY ONLY <4>quorum, <4>acknowledged, QuorumBlocking, BlockingSuperset, Zenon
                    DEF Agree, ClusterMightAgree
                <5> QED BY <5>key, <5>blocking DEF entry, ClusterAgreeCandidateEntries
            <4>replicated. Agree(server, index) \subseteq ClusterAgree(index, term)
                BY <4>acknowledged, <4>candidate
                DEF entry, Agree, ClusterAgree, ClusterReplicated, LogHasTermAt, EntryAgreementEvidence,
                    CandidateEntryEvidenceRetainedInv
            <4>agree. entry \in ClusterAgreeEntries
                <5>blocking. Blocking(ClusterAgree(index, term))
                    BY <4>quorum, <4>replicated, QuorumBlocking, BlockingSuperset, Zenon DEF Agree, ClusterAgree, ClusterReplicated
                <5> QED BY <4>bounds, <4>chosen, <5>blocking DEF entry, ClusterEntries, ClusterAgreeEntries
            <4>inEntries. entry \in ClusterAgreeEntries'
                BY <1>entriesGrow, <4>agree
            <4>inRep. server \in ClusterReplicated(entry.index, entry.term)'
                BY <4>chosen, <4>bounds DEF entry, ClusterReplicated
            <4> QED BY <1>base, <4>chosen, <4>bounds, <4>inEntries, <4>inRep, SMT DEF entry, Committed
        <3>follower. CASE \E request \in AppendRequests:
                            /\ request.mdest = server
                            /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                            /\ request.mterm = currentTerm[server]
                            /\ state[server] # Leader /\ LogOk(request)
            <4> PICK request \in AppendRequests:
                    /\ request.mdest = server
                    /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                    /\ request.mterm = currentTerm[server]
                    /\ state[server] # Leader /\ LogOk(request)
                BY <3>follower
            <4> DEFINE cut == request.mcommitIndex
            <4>post. /\ commitIndex'[server] = cut /\ cut # 0
                     /\ currentTerm'[server] = request.mterm
                BY <1>base, <2>changed, SMT DEF cut, HandleAppendEntriesRequest
            <4> PICK entry \in ClusterAgreeEntries:
                    /\ cut <= entry.index
                    /\ entry.term <= request.mterm
                    /\ IF request.mprevLogIndex < entry.index
                       THEN request.mentries # << >>
                       ELSE request.mprevLogTerm >= entry.term
                BY <4>post DEF cut, AppendCommitCoverageInv, AppendCommitCovered
            <4> PICK replica \in ClusterReplicated(entry.index, entry.term): TRUE
                <5> PICK r \in Server: \E k \in DOMAIN log[r]: entry = [index |-> k, term |-> log[r][k].term]
                    BY DEF ClusterAgreeEntries, ClusterEntries
                <5> QED BY DEF ClusterReplicated
            <4>repKept. /\ replica \in ClusterReplicated(entry.index, entry.term)'
                        /\ entry.index \in DOMAIN log'[replica]
                        /\ SubSeq(log'[replica], 1, entry.index) = SubSeq(log[replica], 1, entry.index)
                BY <1>replicasKeep
            <4>types. /\ replica \in Server /\ log[replica] \in Seq(LogEntry) /\ log'[replica] \in Seq(LogEntry)
                      /\ entry.index \in 1..Len(log[replica]) /\ entry.index \in 1..Len(log'[replica])
                      /\ request.mprevLogIndex \in 0..Len(log[server])
                      /\ request.mentries \in Seq(LogEntry) /\ Len(request.mentries) \in 0..1
                      /\ cut \in 1..entry.index /\ cut <= request.mprevLogIndex + Len(request.mentries)
                      /\ entry.term \in Nat /\ request.mprevLogTerm \in Nat
                BY <1>base, <1>entryTypes, <4>post, <4>repKept, MessageFieldsTypeOK, LenProperties, EmptySeq, SMT
                DEF cut, AppendRequests, MsgTypeOK, ClusterReplicated, RequestCommitIndexBound, LogOk
            <4>copy. /\ cut <= Len(log'[server])
                     /\ SubSeq(log'[server], 1, cut) = SubSeq(log'[replica], 1, cut)
                <5>after. CASE entry.index <= request.mprevLogIndex
                    <6>header. /\ request.mprevLogIndex \in DOMAIN log[server]
                               /\ entry.term <= log[server][request.mprevLogIndex].term
                        BY <1>base, <4>types, <5>after, LenProperties, SMT DEF LogOk
                    <6>serverRep. server \in ClusterReplicated(entry.index, entry.term)
                        BY <5>after, <6>header, SMT DEF EntryContainmentInv
                    <6>serverKept. /\ entry.index \in DOMAIN log'[server]
                                   /\ server \in ClusterReplicated(entry.index, entry.term)'
                        BY <6>serverRep, <1>replicasKeep
                    <6>fullMatch. SubSeq(log'[server], 1, entry.index) = SubSeq(log'[replica], 1, entry.index)
                        <7>b. entry.index \in (1..Len(log'[server])) \cap (1..Len(log'[replica]))
                            BY <1>base, <4>types, <6>serverKept, LenProperties, SMT
                        <7> QED BY <4>types, <4>repKept, <6>serverKept, <7>b DEF ClusterReplicated, LogMatchingInv
                    <6> QED BY <1>base, <4>types, <6>serverKept, <6>fullMatch,
                               EqualSequencePrefixesShorten, LenProperties, SMT
                <5>before. CASE request.mprevLogIndex < entry.index
                    <6> DEFINE next == request.mprevLogIndex + 1
                    <6>nonempty. /\ request.mentries # << >> /\ Len(request.mentries) = 1
                                 /\ next \in 1..entry.index /\ cut <= next
                        BY <4>types, <5>before, EmptySeq, LenProperties, SMT DEF next
                    <6>postNext. /\ next \in 1..Len(log'[server])
                                 /\ log'[server][next].term = request.mentries[1].term
                        <7>1. 1 \in DOMAIN request.mentries /\ request.mentries[1] \in LogEntry
                            BY <4>types, <6>nonempty, LenProperties, ElementOfSeq
                        <7>unchanged. CASE log' = log
                            BY <7>unchanged, <1>base, <4>types, <5>before, <6>nonempty, <7>1, LenProperties, SMT
                            DEF next, LogOk, AppendRequests, HandleAppendEntriesRequest
                        <7>changedLog. CASE log' # log
                            BY <7>changedLog, <1>base, <4>types, <6>nonempty,
                               HandleAppendEntriesRequestChangedLogShape, LenProperties, SMT DEF next, AppendRequests
                        <7> QED BY <7>unchanged, <7>changedLog
                    <6>repNext. /\ next \in 1..Len(log'[replica])
                                /\ log'[replica][next].term = request.mentries[1].term
                        <7>compat. AppendRequestPrefixCompatible(request, log[replica], entry.index)
                            BY DEF ClusterAgreeAppendInv
                        <7>preTerm. log[replica][next].term = request.mentries[1].term
                            BY <5>before, <6>nonempty, <7>compat DEF next, AppendRequestPrefixCompatible
                        <7>sameEntry. log'[replica][next] = log[replica][next]
                            BY <4>types, <6>nonempty, <4>repKept, EqualSequencePrefixesEntryEqual, SMT
                        <7> QED BY <4>types, <6>nonempty, <7>preTerm, <7>sameEntry, SMT
                    <6>nextMatch. SubSeq(log'[server], 1, next) = SubSeq(log'[replica], 1, next)
                        BY <4>types, <6>postNext, <6>repNext, SMT DEF LogMatchingInv
                    <6> QED BY <1>base, <4>types, <6>nonempty, <6>postNext, <6>repNext, <6>nextMatch,
                               EqualSequencePrefixesShorten, SMT
                <5> QED BY <4>types, <5>after, <5>before, SMT
            <4> QED BY <1>entriesGrow, <4>post, <4>repKept, <4>copy DEF Committed
        <3> QED BY <3>shape, <3>leader, <3>follower
    <2> QED BY <2>zero, <2>unchanged, <2>changed
<1> QED BY <1>requests, <1>servers DEF CommitIndexBound, CommittedAnchorInv, AppendCommitCoverageInv

LEMMA CommittedAnchorImpliesSafety ==
    /\ LogVarsTypeOK
    /\ ServerVarsTypeOK
    /\ CommitIndexBound
    /\ LogMatchingPrefixInv
    /\ LeaderClusterAgreeInv
    /\ EntryContainmentInv
    /\ CommittedAnchorInv
    => CommittedPrefixInv /\ LeaderCompletenessInv /\ LogInv /\ QuorumLogInv
<1> SUFFICES ASSUME LogVarsTypeOK, ServerVarsTypeOK, LogMatchingPrefixInv, LeaderClusterAgreeInv,
                    EntryContainmentInv, CommitIndexBound, CommittedAnchorInv
             PROVE CommittedPrefixInv /\ LeaderCompletenessInv /\ LogInv /\ QuorumLogInv
    BY SMT
<1>types. \A s \in Server:
              /\ log[s] \in Seq(LogEntry) /\ commitIndex[s] \in 0..Len(log[s])
              /\ Committed(s) \in Seq(LogEntry) /\ Len(Committed(s)) = commitIndex[s]
    BY SequencePrefixTake, LenProperties, SMT DEF Committed, LogVarsTypeOK, CommitIndexBound
<1>committed. CommittedPrefixInv
    <2> SUFFICES ASSUME NEW server \in Server, Committed(server) # << >>
                 PROVE \E entry \in ClusterAgreeEntries: \E anchor \in ClusterReplicated(entry.index, entry.term):
                           IsPrefix(Committed(server), SubSeq(log[anchor], 1, entry.index))
        BY DEF CommittedPrefixInv, AgreedPrefix
    <2>nonzero. commitIndex[server] > 0
        BY <1>types, SubSeqEmpty, SMT DEF Committed
    <2> PICK entry \in ClusterAgreeEntries:
            /\ commitIndex[server] <= entry.index
            /\ entry.term <= currentTerm[server]
            /\ \E anchor \in ClusterReplicated(entry.index, entry.term):
                   Committed(server) = SubSeq(log[anchor], 1, commitIndex[server])
        BY <2>nonzero, SMT DEF CommittedAnchorInv
    <2> PICK anchor \in ClusterReplicated(entry.index, entry.term):
            Committed(server) = SubSeq(log[anchor], 1, commitIndex[server])
        OBVIOUS
    <2>anchorSlice. /\ SubSeq(log[anchor], 1, entry.index) \in Seq(LogEntry)
                    /\ Len(SubSeq(log[anchor], 1, entry.index)) = entry.index
                    /\ SubSeq(SubSeq(log[anchor], 1, entry.index), 1, commitIndex[server])
                           = SubSeq(log[anchor], 1, commitIndex[server])
        BY <1>types, SequencePrefixTake, SubSeqOfSubSeq, LenProperties, SMT DEF ClusterReplicated
    <2> QED BY <1>types, <2>anchorSlice, SMT DEF IsPrefix
<1>leader. LeaderCompletenessInv
    <2> SUFFICES ASSUME NEW leader \in Server, NEW server \in Server, state[leader] = Leader,
                        currentTerm[leader] >= currentTerm[server]
                 PROVE IsPrefix(Committed(server), log[leader])
        BY SMT DEF LeaderCompletenessInv, CurrentLeaders
    <2>empty. CASE Committed(server) = << >>
        BY <1>types, <2>empty, SequencePrefixEmpty
    <2>nonempty. CASE Committed(server) # << >>
        <3> PICK entry \in ClusterAgreeEntries:
                /\ commitIndex[server] <= entry.index
                /\ entry.term <= currentTerm[server]
                /\ \E anchor \in ClusterReplicated(entry.index, entry.term):
                       Committed(server) = SubSeq(log[anchor], 1, commitIndex[server])
            <4>nonzero. commitIndex[server] > 0 BY <1>types, <2>nonempty, SubSeqEmpty, SMT DEF Committed
            <4> QED BY <4>nonzero, SMT DEF CommittedAnchorInv
        <3> PICK anchor \in ClusterReplicated(entry.index, entry.term):
                Committed(server) = SubSeq(log[anchor], 1, commitIndex[server])
            OBVIOUS
        <3>entryType. entry.term \in Nat /\ currentTerm[server] \in Nat /\ currentTerm[leader] \in Nat
            BY <1>types, ElementOfSeq, SMT DEF ServerVarsTypeOK, ClusterReplicated, LogEntry
        <3>leaderRep. leader \in ClusterReplicated(entry.index, entry.term)
            BY <3>entryType, SMT DEF LeaderClusterAgreeInv, ClusterReplicated
        <3>contains. IsPrefix(SubSeq(log[anchor], 1, entry.index), log[leader])
            BY <3>leaderRep DEF ClusterReplicated, LogMatchingPrefixInv
        <3>sub. /\ SubSeq(log[anchor], 1, entry.index) \in Seq(LogEntry)
                /\ IsPrefix(Committed(server), SubSeq(log[anchor], 1, entry.index))
            BY <1>types, SequencePrefixTake, SubSeqOfSubSeq, LenProperties, SMT DEF ClusterReplicated, IsPrefix
        <3> QED BY <1>types, <3>contains, <3>sub, SequencePrefixTransitive
    <2> QED BY <2>empty, <2>nonempty
<1>log. LogInv
    <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server
                 PROVE IsPrefix(Committed(i), Committed(j)) \/ IsPrefix(Committed(j), Committed(i))
        BY DEF LogInv
    <2>empty. CASE Committed(i) = << >> \/ Committed(j) = << >>
        BY <1>types, <2>empty, SequencePrefixEmpty
    <2>nonempty. CASE Committed(i) # << >> /\ Committed(j) # << >>
        <3> PICK leftEntry \in ClusterAgreeEntries:
                \E anchor \in ClusterReplicated(leftEntry.index, leftEntry.term):
                    IsPrefix(Committed(i), SubSeq(log[anchor], 1, leftEntry.index))
            BY <1>committed, <2>nonempty DEF CommittedPrefixInv, AgreedPrefix
        <3> PICK leftAnchor \in ClusterReplicated(leftEntry.index, leftEntry.term):
                IsPrefix(Committed(i), SubSeq(log[leftAnchor], 1, leftEntry.index))
            OBVIOUS
        <3> PICK rightEntry \in ClusterAgreeEntries:
                \E anchor \in ClusterReplicated(rightEntry.index, rightEntry.term):
                    IsPrefix(Committed(j), SubSeq(log[anchor], 1, rightEntry.index))
            BY <1>committed, <2>nonempty DEF CommittedPrefixInv, AgreedPrefix
        <3> PICK rightAnchor \in ClusterReplicated(rightEntry.index, rightEntry.term):
                IsPrefix(Committed(j), SubSeq(log[rightAnchor], 1, rightEntry.index))
            OBVIOUS
        <3>bounds. /\ leftAnchor \in Server /\ rightAnchor \in Server
                   /\ leftEntry.index \in DOMAIN log[leftAnchor] /\ rightEntry.index \in DOMAIN log[rightAnchor]
                   /\ leftEntry.index \in 1..Len(log[leftAnchor]) /\ rightEntry.index \in 1..Len(log[rightAnchor])
                   /\ log[leftAnchor][leftEntry.index].term = leftEntry.term
                   /\ log[rightAnchor][rightEntry.index].term = rightEntry.term
                   /\ leftEntry.term \in Nat /\ rightEntry.term \in Nat
                   /\ SubSeq(log[leftAnchor], 1, leftEntry.index) \in Seq(LogEntry)
                   /\ SubSeq(log[rightAnchor], 1, rightEntry.index) \in Seq(LogEntry)
                   /\ IsPrefix(SubSeq(log[leftAnchor], 1, leftEntry.index), log[leftAnchor])
                   /\ IsPrefix(SubSeq(log[rightAnchor], 1, rightEntry.index), log[rightAnchor])
            BY <1>types, ElementOfSeq, LenProperties, SequencePrefixTake, SMT DEF ClusterReplicated, LogEntry
        <3>common. \E replica \in {leftAnchor, rightAnchor}:
                       /\ IsPrefix(SubSeq(log[leftAnchor], 1, leftEntry.index), log[replica])
                       /\ IsPrefix(SubSeq(log[rightAnchor], 1, rightEntry.index), log[replica])
            <4>leftLeq. CASE leftEntry.term < rightEntry.term \/
                             (leftEntry.term = rightEntry.term /\ leftEntry.index <= rightEntry.index)
                <5>rep. rightAnchor \in ClusterReplicated(leftEntry.index, leftEntry.term)
                    BY <3>bounds, <4>leftLeq DEF EntryContainmentInv
                <5> QED BY <3>bounds, <5>rep DEF ClusterReplicated, LogMatchingPrefixInv
            <4>rightLeq. CASE rightEntry.term < leftEntry.term \/
                              (rightEntry.term = leftEntry.term /\ rightEntry.index <= leftEntry.index)
                <5>rep. leftAnchor \in ClusterReplicated(rightEntry.index, rightEntry.term)
                    BY <3>bounds, <4>rightLeq DEF EntryContainmentInv
                <5> QED BY <3>bounds, <5>rep DEF ClusterReplicated, LogMatchingPrefixInv
            <4> QED BY <3>bounds, <4>leftLeq, <4>rightLeq, SMT
        <3> PICK replica \in {leftAnchor, rightAnchor}:
                /\ IsPrefix(SubSeq(log[leftAnchor], 1, leftEntry.index), log[replica])
                /\ IsPrefix(SubSeq(log[rightAnchor], 1, rightEntry.index), log[replica])
            BY <3>common
        <3>prefixes. IsPrefix(Committed(i), log[replica]) /\ IsPrefix(Committed(j), log[replica])
            BY <1>types, <3>bounds, SequencePrefixTransitive
        <3> QED BY <1>types, <3>bounds, <3>prefixes, SequencePrefixesComparable
    <2> QED BY <2>empty, <2>nonempty
<1>quorum. QuorumLogInv
    <2> SUFFICES ASSUME NEW server \in Server, NEW quorum \in Quorum
                 PROVE \E replica \in quorum: IsPrefix(Committed(server), log[replica])
        BY DEF QuorumLogInv
    <2>empty. CASE Committed(server) = << >>
        <3> PICK replica \in quorum: TRUE BY QuorumsIntersect
        <3> QED BY <1>types, <2>empty, SequencePrefixEmpty DEF Quorum
    <2>nonempty. CASE Committed(server) # << >>
        <3> PICK entry \in ClusterAgreeEntries:
                \E anchor \in ClusterReplicated(entry.index, entry.term):
                    IsPrefix(Committed(server), SubSeq(log[anchor], 1, entry.index))
            BY <1>committed, <2>nonempty DEF CommittedPrefixInv, AgreedPrefix
        <3> PICK anchor \in ClusterReplicated(entry.index, entry.term):
                IsPrefix(Committed(server), SubSeq(log[anchor], 1, entry.index))
            OBVIOUS
        <3>intersection. ClusterAgree(entry.index, entry.term) \cap quorum # {}
            BY Zenon DEF ClusterAgreeEntries, Blocking
        <3> PICK replica \in ClusterAgree(entry.index, entry.term) \cap quorum: TRUE
            BY <3>intersection
        <3>contains. IsPrefix(SubSeq(log[anchor], 1, entry.index), log[replica])
            BY DEF LogMatchingPrefixInv, ClusterAgree, ClusterReplicated
        <3>typedPrefix. SubSeq(log[anchor], 1, entry.index) \in Seq(LogEntry)
            BY <1>types, SequencePrefixTake, LenProperties DEF ClusterReplicated
        <3> QED BY <1>types, <3>contains, <3>typedPrefix, SequencePrefixTransitive DEF Quorum
    <2> QED BY <2>empty, <2>nonempty
<1> QED BY <1>committed, <1>leader, <1>log, <1>quorum

------------------------------------------------------------------------

THEOREM CurrentTermReplicaEvidenceInvariant == Spec => []CurrentTermReplicaEvidenceInv
    BY CurrentTermReplicaEvidenceInit, CurrentTermReplicaEvidenceNext,
        ServerVarsTypeOKInvariant, LogVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogTermBoundInvariant, RequestCommitIndexBoundInvariant, ActiveLeaderWonInvariant,
        CurrentTermMonotonicNext,
        MessagesMonotonicNext, PTL DEF Spec

THEOREM LeaderMatchResponseInvariant == Spec => []LeaderMatchResponseInv
    BY LeaderMatchResponseInit, LeaderMatchResponseNext,
        ServerVarsTypeOKInvariant, LeaderVarsTypeOKInvariant, MsgTypeOKInvariant,
        MessagesMonotonicNext, PTL DEF Spec

THEOREM SuccessfulResponseLowerEvidenceInvariant == Spec => []SuccessfulResponseLowerEvidenceInv
<1> QED BY SuccessfulResponseLowerEvidenceInit, SuccessfulResponseLowerEvidenceNext,
    ServerVarsTypeOKInvariant, LogVarsTypeOKInvariant, MsgTypeOKInvariant, LogTermBoundInvariant,
    RequestIndexBoundInvariant, ResponseIndexBoundInvariant, RequestCommitIndexBoundInvariant,
    CandidateCurrentTermFreeInvariant, TermOrderingInvariant, ActiveAppendRequestSnapshotInvariant,
    SameTermEntryIntervalsInvariant, CurrentTermReplicaEvidenceInvariant,
    MessagesMonotonicNext, PTL
    DEF Spec

THEOREM EntryContainmentInvariant == Spec => []EntryContainmentInv
    BY CandidateNewerLogPrefixesInvariant, SameTermEntryIntervalsInvariant,
        CandidatePrefixStructureImpliesEntryContainment, PTL

THEOREM CommittedAnchorInductionInvariant ==
    Spec => /\ []CommitIndexBound
            /\ []CommittedAnchorInv
            /\ []AppendCommitCoverageInv
<1>stutter. UNCHANGED vars => StableCandidateReplicaPrefixes
    BY ONLY Zenon DEF vars, StableCandidateReplicaPrefixes, ClusterReplicated
<1> QED BY CommittedAnchorInductionInit, CommittedAnchorInductionNext,
    CandidateEntryEvidenceRetainedInvariant, TermOrderingInvariant,
    ClusterAgreeSupportInvariant, CandidateReplicaPrefixesProperty, <1>stutter,
    ServerVarsTypeOKInvariant, LeaderVarsTypeOKInvariant, LogVarsTypeOKInvariant, MsgTypeOKInvariant,
    NextIndexBoundInvariant, RequestCommitIndexBoundInvariant,
    CurrentTermReplicaEvidenceInvariant, LeaderMatchResponseInvariant, SuccessfulResponseLowerEvidenceInvariant,
    ClusterLogMatchingInvariant, EntryContainmentInvariant,
    CurrentTermMonotonicNext,
    MessagesMonotonicNext, PTL DEF Spec

THEOREM CommitIndexBoundInvariant == Spec => []CommitIndexBound
    BY CommittedAnchorInductionInvariant, PTL

THEOREM CommittedAnchorInvariant == Spec => []CommittedAnchorInv
    BY CommittedAnchorInductionInvariant

THEOREM LeaderCommitPhaseInvariant == Spec => []LeaderCommitPhaseInv
<1>agreement. Spec => []AgreeIndexesMonotonic
    <2>stutter. UNCHANGED vars => AgreeIndexesMonotonic
        BY ONLY Zenon DEF AgreeIndexesMonotonic, AgreeIndexes, Agree, vars
    <2> QED BY <2>stutter, AgreeIndexesMonotonicProperty, PTL
<1> QED BY LeaderCommitPhaseInit, LeaderCommitPhaseNext,
        CandidateCurrentTermFreeInvariant, CommitIndexBoundInvariant,
        ServerVarsTypeOKInvariant, LogVarsTypeOKInvariant, MsgTypeOKInvariant,
        <1>agreement, PTL DEF Spec

THEOREM LeaderNewCommitIndexBoundInvariant == Spec => []LeaderNewCommitIndexBoundInv
    BY LeaderCommitPhaseImpliesLeaderNewCommitIndexBound,
        LogVarsTypeOKInvariant, LeaderCommitPhaseInvariant, PTL

THEOREM MonotonicCommitIndexProperty == Spec => [][MonotonicCommitIndex]_vars
    BY LogVarsTypeOKInvariant, MsgTypeOKInvariant,
        LeaderNewCommitIndexBoundInvariant, MonotonicCommitIndexNext, PTL DEF Spec

THEOREM CommittedPrefixSafetyInvariant ==
    Spec => /\ []CommittedPrefixInv
            /\ []LeaderCompletenessInv
            /\ []LogInv
            /\ []QuorumLogInv
            /\ [][MonotonicCommitIndex]_vars
<1> QED BY CommitIndexBoundInvariant, CommittedAnchorInvariant, LogVarsTypeOKInvariant, ServerVarsTypeOKInvariant,
    EntryContainmentInvariant, LogMatchingPrefixInvariant, ClusterAgreeSupportInvariant,
    CommittedAnchorImpliesSafety, MonotonicCommitIndexProperty, PTL

=====================================================================
