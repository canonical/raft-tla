--------------- MODULE proof_cluster_committed ----------------
\* proof_cluster_committed.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_log_matching_inv, proof_log_term_monotonic, proof_commitindex

USE ServerStatesDistinct, MessageTypesDistinct

GrantTermBoundInv ==
    \A voter, candidate \in Server: \A term \in Nat:
        Grant(voter, candidate, term) => term <= currentTerm[voter]

\* All servers that have replicated a given log entry at a specific index and term.
ClusterReplicated(index, term) == { i \in Server : /\ index \in DOMAIN log[i]
                                                   /\ log[i][index].term = term }

\* All servers that have agreed on a given log entry at a specific index and term during the entry term itself.
\* A leader can only commit entries replicated in its own term. Similarly, a cluster-wide agreement on an entry
\* requires that it has been replicated by a quorum of servers *in the term it was created in*. This property
\* is useful as it captures the same term-only agreement, but from the holistic point of view of the entire cluster.
\* Nodes can only learn about agreement *after* it happened, but once it happened, the cluster i guaranteed to 
\* *eventually* learn about it. This makes this property somehow more stable and easier to reason about.
ClusterAgree(index, term) == { 
    i \in ClusterReplicated(index, term) :
        \* either the one that generated the entry
        \/ Won(i, term)
        \* or a follower that has acknowledged the entry
        \/ \E m \in messages: 
            /\ m.mtype = AppendEntriesResponse
            /\ m.mmatchIndex = index
            /\ m.mterm = term 
            /\ m.msuccess = TRUE 
            /\ m.msource = i }

ClusterEntries ==
    UNION {
        {[index |-> k, term |-> log[i][k].term] : k \in DOMAIN log[i]} :
        i \in Server
    }

\* This is the set of log entries that have been agreed upon. Given that entries
\* can only be agreed in their own term, this set is *sparse* and does not contain
\* all committed entries.
\* This set can only grow over time as more entries are agreed upon.
ClusterAgreeEntries ==
    {entry \in ClusterEntries : Blocking(ClusterAgree(entry.index, entry.term))}

StableClusterAgreeEntries == ClusterAgreeEntries \subseteq ClusterAgreeEntries'

EntryAgreementEvidence(server, index, term) ==
    \/ Won(server, term)
    \/ \E response \in messages:
           /\ response.mtype = AppendEntriesResponse
           /\ response.msuccess
           /\ response.msource = server
           /\ response.mterm = term
           /\ response.mmatchIndex = index

\* Servers that have already agreed, or can still agree without decreasing their term.
ClusterMightAgree(index, term) ==
    {server \in Server:
        currentTerm[server] <= term \/ EntryAgreementEvidence(server, index, term)}

HistoricalEntryKeys ==
    {[index |-> edge.index, term |-> edge.term]: edge \in HistoricalEntryEdges}

\* Historical keys whose potential agreeing servers intersect every election quorum.
ClusterAgreeCandidateEntries ==
    {entry \in HistoricalEntryKeys:
        Blocking(ClusterMightAgree(entry.index, entry.term))}

VoteRequestCoversEntry(request, entry) ==
    \/ request.mlastLogTerm > entry.term
    \/ /\ request.mlastLogTerm = entry.term
       /\ request.mlastLogIndex >= entry.index

PositiveVoteRequestOriginInv ==
    \A response \in messages:
        response.mtype = RequestVoteResponse /\ response.mvoteGranted =>
            \E request \in messages:
                /\ request.mtype = RequestVoteRequest
                /\ request.msource = response.mdest
                /\ request.mdest = response.msource
                /\ request.mterm = response.mterm

CandidateRequestSnapshotInv ==
    \A candidate \in Server: \A request \in messages:
        /\ state[candidate] = Candidate
        /\ request.mtype = RequestVoteRequest
        /\ request.msource = candidate
        /\ request.mterm = currentTerm[candidate]
        => /\ request.mlastLogTerm = LastTerm(log[candidate])
           /\ request.mlastLogIndex = Len(log[candidate])

AppendRequestSenderWonInv ==
    \A request \in AppendRequests: Won(request.msource, request.mterm)

AppendRequestSenderNotCandidateInv ==
    \A request \in AppendRequests:
        request.mterm = currentTerm[request.msource] => state[request.msource] # Candidate

SuccessfulResponseRecipientWonInv ==
    \A response \in messages:
        response.mtype = AppendEntriesResponse /\ response.msuccess =>
            Won(response.mdest, response.mterm)

RequestAcknowledgmentAnchorInv ==
    \A request \in AppendRequests: \A entry \in HistoricalEntryKeys:
        /\ entry.term = request.mterm
        /\ entry.index = request.mprevLogIndex + Len(request.mentries)
        => IF request.mentries = << >>
           THEN request.mprevLogTerm = entry.term
           ELSE request.mentries[1].term = entry.term

CandidateEntryEvidenceRetainedInv ==
    \A entry \in ClusterAgreeCandidateEntries: \A server \in Server:
        EntryAgreementEvidence(server, entry.index, entry.term) =>
            LogHasTermAt(server, entry.term, entry.index)

CandidateNewerLogPrefixesInv ==
    \A server \in Server: \A index \in DOMAIN log[server]:
        \A entry \in ClusterAgreeCandidateEntries:
            entry.term < log[server][index].term =>
                /\ entry.index <= index
                /\ LogHasTermAt(server, entry.term, entry.index)

HistoricalVoteProtectionInv ==
    \A request \in messages: \A entry \in ClusterAgreeCandidateEntries:
        /\ request.mtype = RequestVoteRequest
        /\ entry.term < request.mterm
        /\ Grant(request.mdest, request.msource, request.mterm)
        /\ EntryAgreementEvidence(request.mdest, entry.index, entry.term)
        => VoteRequestCoversEntry(request, entry)

CandidateAppendPrefixInv ==
    \A request \in AppendRequests: \A entry \in ClusterAgreeCandidateEntries:
        entry.term <= request.mterm =>
            \A server \in ClusterReplicated(entry.index, entry.term):
                /\ request.mprevLogIndex < entry.index
                /\ request.mentries # << >>
                => request.mentries[1].term = log[server][request.mprevLogIndex + 1].term

\* Every existing replica retains its full prefix through a candidate entry.
StableCandidateReplicaPrefixes ==
    \A entry \in ClusterAgreeCandidateEntries:
        \A server \in ClusterReplicated(entry.index, entry.term):
            /\ entry.index \in DOMAIN log'[server]
            /\ SubSeq(log'[server], 1, entry.index)
                   = SubSeq(log[server], 1, entry.index)

HistoricalNewerEntryBoundaryInv ==
    \A edge \in HistoricalEntryEdges: \A entry \in ClusterAgreeCandidateEntries:
        entry.term < edge.term =>
            /\ entry.index < edge.index
            /\ entry.term <= edge.previous

HistoricalSameTermBoundaryInv ==
    \A left, right \in HistoricalEntryEdges:
        left.term = right.term /\ left.index < right.index =>
            right.previous = right.term

ActiveAppendRequestSnapshotInv ==
    \A request \in AppendRequests:
        /\ currentTerm[request.msource] = request.mterm
        /\ state[request.msource] = Leader
        => /\ request.mprevLogIndex > 0 =>
                  log[request.msource][request.mprevLogIndex].term = request.mprevLogTerm
           /\ \A offset \in DOMAIN request.mentries:
                  request.mentries[offset] =
                      log[request.msource][request.mprevLogIndex + offset]

VoteRequestsUniformInv ==
    \A left, right \in messages:
        /\ left.mtype = RequestVoteRequest /\ right.mtype = RequestVoteRequest
        /\ left.msource = right.msource /\ left.mterm = right.mterm
        => /\ left.mlastLogTerm = right.mlastLogTerm
           /\ left.mlastLogIndex = right.mlastLogIndex

LeaderCandidateEntryInv ==
    \A leader \in Server: \A entry \in ClusterAgreeCandidateEntries:
        /\ state[leader] = Leader /\ entry.term <= currentTerm[leader]
        => LogHasTermAt(leader, entry.term, entry.index)


SameTermEntryIntervalsInv ==
    \A left, right \in Server:
        \A high \in DOMAIN log[left]: \A low \in DOMAIN log[right]:
            /\ low <= high
            /\ log[left][high].term = log[right][low].term
            => /\ low \in DOMAIN log[left]
               /\ log[left][low].term = log[right][low].term


AppendRequestPrefixCompatible(request, entries, endpoint) ==
    /\ request.mprevLogIndex < endpoint
    /\ request.mentries # << >>
    => request.mentries[1].term = entries[request.mprevLogIndex + 1].term

LeaderClusterAgreeInv ==
    \A leader \in Server: \A entry \in ClusterAgreeEntries:
        /\ state[leader] = Leader
        /\ entry.term <= currentTerm[leader]
        => /\ entry.index \in DOMAIN log[leader]
           /\ log[leader][entry.index].term = entry.term

ClusterAgreeAppendInv ==
    \A request \in AppendRequests: \A entry \in ClusterAgreeEntries:
        entry.term <= request.mterm =>
            \A server \in ClusterReplicated(entry.index, entry.term):
                AppendRequestPrefixCompatible(request, log[server], entry.index)

\* Any new elected leader must have all cluster-agreed entries in its log.
\* This is a hard requirement for any new leader in the cluster.
NewLeaderCandidateEntryCompleteness ==
    \A leader \in Server:
        BecomeLeader(leader) =>
            \A entry \in ClusterAgreeCandidateEntries':
                entry.term <= currentTerm'[leader] =>
                    LogHasTermAt(leader, entry.term, entry.index)'

---------------------------------------------------------------

LEMMA SendInvariantImpliesGrantTermBound ==
    /\ MsgTypeOK
    /\ SendInvariant
    => GrantTermBoundInv
    BY MessageFieldsTypeOK
    DEF MsgTypeOK, SendInvariant, GrantTermBoundInv, Grant

LEMMA AppendEntriesSenderSnapshot ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    => \A leader, recipient \in Server:
        AppendEntries(leader, recipient) =>
            LET request == AppendEntriesMessage(leader, recipient) IN
            /\ request.mprevLogIndex > 0 =>
                   log[leader][request.mprevLogIndex].term = request.mprevLogTerm
            /\ \A offset \in DOMAIN request.mentries:
                   request.mentries[offset] = log[leader][request.mprevLogIndex + offset]
<1> SUFFICES ASSUME NEW leader \in Server, NEW recipient \in Server,
                    LogVarsTypeOK, LeaderVarsTypeOK, AppendEntries(leader, recipient)
             PROVE LET request == AppendEntriesMessage(leader, recipient) IN
            /\ request.mprevLogIndex > 0 =>
                   log[leader][request.mprevLogIndex].term = request.mprevLogTerm
            /\ \A offset \in DOMAIN request.mentries:
                   request.mentries[offset] = log[leader][request.mprevLogIndex + offset]
    OBVIOUS
<1>types. /\ log[leader] \in Seq(LogEntry) /\ nextIndex[leader][recipient] \in Nat
            /\ 1 <= nextIndex[leader][recipient]
    BY DEF LogVarsTypeOK, LeaderVarsTypeOK
<1>previous.
    nextIndex[leader][recipient] - 1 > 0 =>
        log[leader][nextIndex[leader][recipient] - 1].term = AppendEntriesPrevLogTerm(leader, recipient)
    BY DEF AppendEntriesPrevLogTerm
<1>last. /\ AppendEntriesLastEntry(leader, recipient) \in Nat
           /\ AppendEntriesLastEntry(leader, recipient) <= Len(log[leader])
    BY AppendEntriesLastEntryTypeOK
<1>elements. \A position \in
                 nextIndex[leader][recipient]..AppendEntriesLastEntry(leader, recipient):
                 log[leader][position] \in LogEntry
    BY <1>types, <1>last, ElementOfSeq
<1>length. Len(AppendEntriesEntries(leader, recipient)) =
               IF nextIndex[leader][recipient] <= AppendEntriesLastEntry(leader, recipient)
               THEN AppendEntriesLastEntry(leader, recipient) - nextIndex[leader][recipient] + 1
               ELSE 0
    BY <1>types, <1>last, <1>elements, SubSeqProperties DEF AppendEntriesEntries
<1>domain. DOMAIN AppendEntriesEntries(leader, recipient) =
               1..Len(AppendEntriesEntries(leader, recipient))
    BY AppendEntriesEntriesTypeOK, LenProperties
<1>payload.
    \A offset \in DOMAIN AppendEntriesEntries(leader, recipient):
        AppendEntriesEntries(leader, recipient)[offset] =
            log[leader][nextIndex[leader][recipient] - 1 + offset]
    <2> SUFFICES ASSUME NEW offset \in DOMAIN AppendEntriesEntries(leader, recipient)
                 PROVE AppendEntriesEntries(leader, recipient)[offset] =
                           log[leader][nextIndex[leader][recipient] - 1 + offset]
        OBVIOUS
    <2>bounds. offset \in 1..(AppendEntriesLastEntry(leader, recipient) - nextIndex[leader][recipient] + 1)
        BY <1>types, <1>last, <1>length, <1>domain, SMT
    <2>entry. AppendEntriesEntries(leader, recipient)[offset] =
                  log[leader][offset + nextIndex[leader][recipient] - 1]
        BY <1>types, <1>last, <1>elements, <2>bounds, SubSeqProperties
        DEF AppendEntriesEntries
    <2> QED BY <1>types, <1>domain, <2>entry, SMT
<1> QED BY <1>previous, <1>payload DEF AppendEntriesMessage

LEMMA NextContinuingLeaderTermShape ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ [Next]_vars
    =>
        \A leader \in Server:
            state[leader] = Leader /\ state'[leader] = Leader
            => currentTerm'[leader] = currentTerm[leader]
<1> SUFFICES ASSUME ServerVarsTypeOK, MsgTypeOK, [Next]_vars, NEW leader \in Server,
                    state[leader] = Leader, state'[leader] = Leader
             PROVE currentTerm'[leader] = currentTerm[leader]
    OBVIOUS
<1>types. /\ currentTerm \in [Server -> Nat]
            /\ state \in [Server -> {Follower, Candidate, Leader}]
            /\ messages \subseteq Message
    BY DEF MsgTypeOK, ServerVarsTypeOK
<1>fields. \A m \in messages: m.mdest \in Server
    BY <1>types, MessageFieldsTypeOK
<1>handlers. \A m \in messages:
        HandleMsg(m.mdest, m.msource, m) => UNCHANGED currentTerm
    BY DEF HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse
<1>timeout. CASE \E i \in Server: Timeout(i)
    BY <1>timeout, <1>types DEF Timeout
<1>update. CASE \E m \in messages: UpdateTerm(m.mdest, m.msource, m)
    BY <1>update, <1>types, <1>fields DEF UpdateTerm
<1>unchanged. CASE UNCHANGED currentTerm
    BY <1>unchanged
<1> QED BY <1>timeout, <1>update, <1>unchanged, <1>handlers
    DEF Next, vars, Restart, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, AppendEntries, LeaderStepDown, Receive

LEMMA NextNewLeaderShape ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ [Next]_vars
    =>
        \A leader \in Server:
            /\ state[leader] # Leader
            /\ state'[leader] = Leader
            => BecomeLeader(leader)
<1> SUFFICES ASSUME ServerVarsTypeOK, MsgTypeOK, [Next]_vars, NEW leader \in Server,
                    state[leader] # Leader, state'[leader] = Leader
             PROVE BecomeLeader(leader)
    OBVIOUS
<1>types. /\ state \in [Server -> {Follower, Candidate, Leader}]
            /\ messages \subseteq Message
    BY DEF MsgTypeOK, ServerVarsTypeOK
<1>fields. \A m \in messages: m.mdest \in Server
    BY <1>types, MessageFieldsTypeOK
<1>append. \A m \in messages:
        HandleAppendEntriesRequest(m.mdest, m.msource, m) =>
            \/ UNCHANGED state
            \/ state' = [state EXCEPT ![m.mdest] = Follower]
    BY DEF HandleAppendEntriesRequest
<1>handlers. \A m \in messages:
        HandleMsg(m.mdest, m.msource, m) =>
            \/ UNCHANGED state
            \/ state' = [state EXCEPT ![m.mdest] = Follower]
    BY <1>append
    DEF HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesResponse
<1>unchanged. CASE UNCHANGED state
    BY <1>unchanged
<1>follower. CASE \E i \in Server: state' = [state EXCEPT ![i] = Follower]
    BY <1>follower, <1>types
<1>candidate. CASE \E i \in Server: state' = [state EXCEPT ![i] = Candidate]
    BY <1>candidate, <1>types
<1>election. CASE \E i \in Server: BecomeLeader(i)
    <2> PICK i \in Server: BecomeLeader(i) BY <1>election
    <2>actor. i = leader BY <1>types, SMT DEF BecomeLeader
    <2> QED BY <2>actor
<1> QED BY <1>unchanged, <1>follower, <1>candidate, <1>election,
           <1>handlers, <1>fields
    DEF Next, vars, Restart, Timeout, ClientRequest, AdvanceCommitIndex,
        AppendEntries, LeaderStepDown, Receive, UpdateTerm

LEMMA CandidateReplicaPrefixesNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LogTermBoundInv
    /\ CandidateAppendPrefixInv
    /\ [Next]_vars
    => StableCandidateReplicaPrefixes
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, ServerVarsTypeOK,
                    LogTermBoundInv, CandidateAppendPrefixInv, [Next]_vars,
                    NEW entry \in ClusterAgreeCandidateEntries,
                    NEW server \in ClusterReplicated(entry.index, entry.term)
             PROVE /\ entry.index \in DOMAIN log'[server]
                   /\ SubSeq(log'[server], 1, entry.index)
                          = SubSeq(log[server], 1, entry.index)
    BY DEF StableCandidateReplicaPrefixes
<1>replica. /\ server \in Server /\ entry.index \in DOMAIN log[server]
            /\ log[server][entry.index].term = entry.term
    BY DEF ClusterReplicated
<1>types. /\ server \in Server
          /\ log \in [Server -> Seq(LogEntry)]
          /\ log[server] \in Seq(LogEntry)
          /\ entry.index \in 1..Len(log[server])
    BY <1>replica, LenProperties DEF LogVarsTypeOK
<1>client. CASE \E leader \in Server, value \in Value: ClientRequest(leader, value)
    <2> PICK leader \in Server, value \in Value: ClientRequest(leader, value)
        BY <1>client
    <2>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
        BY ClientLogEntryTypeOK
    <2>same. CASE server = leader
        <3>shape. log'[server] =
                Append(log[server], [term |-> currentTerm[leader], value |-> value])
            BY <2>same, <1>types DEF ClientRequest
        <3>domain. entry.index \in DOMAIN log'[server]
            BY <1>types, <2>newEntry, <3>shape, AppendProperties, LenProperties
        <3>prefix. SubSeq(log'[server], 1, entry.index)
                      = SubSeq(log[server], 1, entry.index)
            BY <1>types, <2>newEntry, <3>shape, AppendRetainsSequencePrefix
        <3> QED BY <3>domain, <3>prefix
    <2>other. CASE server # leader
        BY <2>other, <1>replica, <1>types DEF ClientRequest
    <2> QED BY <2>same, <2>other
<1>append. CASE \E m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
    <2> PICK m \in messages:
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        BY <1>append
    <2>messageTypes. /\ m.mdest \in Server /\ m.msource \in Server
                    /\ m.mprevLogIndex \in Nat
        BY MessageFieldsTypeOK DEF MsgTypeOK
    <2>other. CASE server # m.mdest
        BY <2>other, <1>replica, <1>types, <2>messageTypes DEF HandleAppendEntriesRequest
    <2>unchanged. CASE log' = log
        BY <2>unchanged, <1>replica
    <2>changed. CASE server = m.mdest /\ log' # log
        <3>shape. /\ m.mprevLogIndex \in 0..Len(log[server])
                  /\ m.mentries[1] \in LogEntry
                  /\ Len(log'[server]) = m.mprevLogIndex + 1
            BY <2>changed, HandleAppendEntriesRequestChangedLogShape
        <3>term. entry.term <= m.mterm
            BY <2>changed, <1>replica, <1>types, <2>messageTypes, SMT
            DEF HandleAppendEntriesRequest, LogTermBoundInv
        <3>compatible. /\ m.mprevLogIndex < entry.index /\ m.mentries # << >>
            => m.mentries[1].term = log[server][m.mprevLogIndex + 1].term
            BY <3>term DEF CandidateAppendPrefixInv, AppendRequests
        <3>cut. entry.index <= m.mprevLogIndex
            BY <2>changed, <1>types, <2>messageTypes, <3>compatible, SMT
            DEF HandleAppendEntriesRequest
        <3>update. log'[server] =
                Append(SubSeq(log[server], 1, m.mprevLogIndex), m.mentries[1])
            BY <2>changed, <1>types DEF HandleAppendEntriesRequest
        <3>postType. log'[server] \in Seq(LogEntry)
            BY <1>types, <3>shape, <3>update, SubSeqTypeOK, AppendProperties
        <3>domain. entry.index \in DOMAIN log'[server]
            BY <1>types, <3>shape, <3>cut, <3>postType, LenProperties
        <3>bounds. entry.index \in 1..m.mprevLogIndex
            BY <1>types, <3>shape, <3>cut, SMT
        <3>prefix. SubSeq(log'[server], 1, entry.index)
                      = SubSeq(log[server], 1, entry.index)
            BY <1>types, <3>shape, <3>bounds, <3>update, TruncateAppendRetainsPrefix
        <3> QED BY <3>domain, <3>prefix
    <2> QED BY <2>other, <2>unchanged, <2>changed
<1>unchanged. CASE log' = log
    BY <1>unchanged, <1>replica
<1> QED BY <1>client, <1>append, <1>unchanged, NextLogChangeShape

LEMMA ClusterAgreeEntriesAreCandidateEntries ==
    ClusterAgreeEntries \subseteq ClusterAgreeCandidateEntries
<1> SUFFICES ASSUME NEW entry \in ClusterAgreeEntries
             PROVE entry \in ClusterAgreeCandidateEntries
    BY DEF ClusterAgreeEntries, ClusterAgreeCandidateEntries
<1>key. entry \in HistoricalEntryKeys
    BY Isa DEF ClusterAgreeEntries, ClusterEntries, HistoricalEntryKeys,
        HistoricalEntryEdges, LogEntryEdge
<1>agree. ClusterAgree(entry.index, entry.term)
              \subseteq ClusterMightAgree(entry.index, entry.term)
    BY DEF ClusterAgree, ClusterReplicated, ClusterMightAgree, EntryAgreementEvidence
<1>blocking. Blocking(ClusterMightAgree(entry.index, entry.term))
    BY <1>agree, SMT
    DEF Blocking, ClusterAgreeEntries, ClusterMightAgree
<1> QED BY <1>key, <1>blocking DEF Blocking, ClusterAgreeCandidateEntries

\* Candidate-prefix retention preserves replicas; growing messages preserve agreement evidence.
LEMMA ClusterAgreePrefixesAndMessagesPreserveEntries ==
    /\ LogVarsTypeOK /\ LogVarsTypeOK'
    /\ MessagesMonotonic
    /\ StableCandidateReplicaPrefixes
    => StableClusterAgreeEntries
<1> SUFFICES ASSUME LogVarsTypeOK, LogVarsTypeOK', MessagesMonotonic,
                    StableCandidateReplicaPrefixes,
                    NEW entry \in ClusterAgreeEntries
             PROVE entry \in ClusterAgreeEntries'
    BY DEF StableClusterAgreeEntries
<1>candidate. entry \in ClusterAgreeCandidateEntries
    BY ClusterAgreeEntriesAreCandidateEntries
<1>replicas. ClusterReplicated(entry.index, entry.term)
                \subseteq ClusterReplicated(entry.index, entry.term)'
    <2> SUFFICES ASSUME NEW server \in ClusterReplicated(entry.index, entry.term)
                 PROVE server \in ClusterReplicated(entry.index, entry.term)'
        BY SMT
    <2>prefix. /\ entry.index \in DOMAIN log'[server]
               /\ SubSeq(log'[server], 1, entry.index)
                      = SubSeq(log[server], 1, entry.index)
        BY <1>candidate DEF StableCandidateReplicaPrefixes
    <2>types. /\ server \in Server
              /\ entry.index \in 1..entry.index
              /\ entry.index <= Len(log[server])
              /\ entry.index <= Len(log'[server])
        BY <2>prefix, LenProperties, SMT DEF LogVarsTypeOK, ClusterReplicated
    <2>same. log'[server][entry.index] = log[server][entry.index]
        BY <2>prefix, <2>types, EqualSequencePrefixesEntryEqual DEF LogVarsTypeOK
    <2> QED BY <2>prefix, <2>same DEF ClusterReplicated
<1>won. \A server, term: Won(server, term) => Won(server, term)'
    BY DEF MessagesMonotonic, Won, Started, VoteFor, Grant
<1>agree. ClusterAgree(entry.index, entry.term)
              \subseteq ClusterAgree(entry.index, entry.term)'
    BY <1>replicas, <1>won DEF MessagesMonotonic, ClusterAgree
<1>entries. entry \in ClusterEntries'
    BY <1>replicas DEF ClusterAgreeEntries, ClusterEntries, ClusterReplicated
<1>blocking. Blocking(ClusterAgree(entry.index, entry.term)')
    BY <1>agree, BlockingSuperset, SMT
    DEF Blocking, ClusterAgreeEntries, ClusterAgree, ClusterReplicated
<1> QED BY <1>entries, <1>blocking DEF ClusterAgreeEntries



LEMMA AppendRequestSenderWonInit == Init => AppendRequestSenderWonInv
    BY DEF Init, AppendRequestSenderWonInv, AppendRequests

LEMMA AppendRequestSenderWonNext ==
    /\ MsgTypeOK'
    /\ ActiveLeaderWonInv
    /\ AppendRequestSenderWonInv
    /\ [Next]_vars
    => AppendRequestSenderWonInv'
<1> SUFFICES ASSUME MsgTypeOK', ActiveLeaderWonInv, AppendRequestSenderWonInv, [Next]_vars,
                    NEW request \in AppendRequests'
             PROVE Won(request.msource, request.mterm)'
    BY DEF AppendRequestSenderWonInv
<1>old. CASE request \in messages
    BY <1>old, NextWonMonotonicShape DEF AppendRequestSenderWonInv, AppendRequests
<1>new. CASE request \notin messages
    <2>send. /\ request.msource \in Server /\ request.mdest \in Server
              /\ AppendEntries(request.msource, request.mdest)
              /\ request = AppendEntriesMessage(request.msource, request.mdest)
        BY <1>new, NextNewAppendRequestShape, MessageFieldsTypeOK DEF AppendRequests, MsgTypeOK
    <2>won. Won(request.msource, currentTerm[request.msource])
        BY <2>send DEF ActiveLeaderWonInv, AppendEntries
    <2> QED BY <2>send, <2>won, NextWonMonotonicShape DEF AppendEntriesMessage
<1> QED BY <1>old, <1>new

LEMMA SuccessfulResponseRecipientWonInit == Init => SuccessfulResponseRecipientWonInv
    BY DEF Init, SuccessfulResponseRecipientWonInv

LEMMA NextNewPositiveVoteResponseShape ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ [Next]_vars
    => \A response \in messages' \ messages:
           response.mtype = RequestVoteResponse /\ response.mvoteGranted =>
               \E request \in messages:
                   /\ request.mtype = RequestVoteRequest
                   /\ HandleRequestVoteRequest(request.mdest, request.msource, request)
                   /\ response.msource = request.mdest
                   /\ response.mdest = request.msource
                   /\ response.mterm = request.mterm
                   /\ LogUpToDate(request.mdest, request)
<1> SUFFICES ASSUME MsgTypeOK, ServerVarsTypeOK, [Next]_vars,
                    NEW response \in messages' \ messages,
                    response.mtype = RequestVoteResponse, response.mvoteGranted
             PROVE \E request \in messages:
                   /\ request.mtype = RequestVoteRequest
                   /\ HandleRequestVoteRequest(request.mdest, request.msource, request)
                   /\ response.msource = request.mdest
                   /\ response.mdest = request.msource
                   /\ response.mterm = request.mterm
                   /\ LogUpToDate(request.mdest, request)
    OBVIOUS
<1>receive. CASE \E request \in messages: Receive(request)
    <2> PICK request \in messages: Receive(request) BY <1>receive
    <2>vote. CASE request.mtype = RequestVoteRequest
        <3>handled. HandleRequestVoteRequest(request.mdest, request.msource, request)
            BY <2>vote, MessageFieldsTypeOK
            DEF MsgTypeOK, Receive, UpdateTerm, HandleMsg
        <3>fields. /\ response.msource = request.mdest
                   /\ response.mdest = request.msource
                   /\ response.mterm = request.mterm
                   /\ LogUpToDate(request.mdest, request)
            BY <3>handled, MessageFieldsTypeOK, SMT
            DEF MsgTypeOK, ServerVarsTypeOK, HandleRequestVoteRequest, VoteGrant,
                Send, WithMessage, WithMessages
        <3> QED BY <2>vote, <3>handled, <3>fields
    <2>other. CASE request.mtype # RequestVoteRequest
        BY <2>other, MessageFieldsTypeOK
        DEF MsgTypeOK, Receive, UpdateTerm, HandleMsg, HandleRequestVoteResponse,
            HandleAppendEntriesRequest, HandleAppendEntriesResponse,
            Send, WithMessage, WithMessages
    <2> QED BY <2>vote, <2>other
<1>other. CASE ~(\E request \in messages: Receive(request))
    BY <1>other
    DEF Next, vars, Restart, Timeout, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, AppendEntries, AppendEntriesMessage, LeaderStepDown,
        Send, WithMessage, WithMessages, RequestVoteRequests
<1> QED BY <1>receive, <1>other

LEMMA NextNewSuccessfulAppendResponseShape ==
    /\ MsgTypeOK
    /\ [Next]_vars
    => \A response \in messages' \ messages:
           response.mtype = AppendEntriesResponse /\ response.msuccess =>
               \E request \in AppendRequests:
                   /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                   /\ response.mdest = request.msource
                   /\ response.mterm = request.mterm
<1> SUFFICES ASSUME MsgTypeOK, [Next]_vars,
                    NEW response \in messages' \ messages,
                    response.mtype = AppendEntriesResponse, response.msuccess
             PROVE \E request \in AppendRequests:
                   /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                   /\ response.mdest = request.msource
                   /\ response.mterm = request.mterm
    OBVIOUS
<1>receive. CASE \E request \in messages: Receive(request)
    BY <1>receive, MessageFieldsTypeOK
    DEF MsgTypeOK, Receive, UpdateTerm,
        HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse,
        AppendRequests, Send, WithMessage, WithMessages
<1>other. CASE ~(\E request \in messages: Receive(request))
    BY <1>other
    DEF Next, vars, Restart, Timeout, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, AppendEntries, AppendEntriesMessage, LeaderStepDown,
        Send, WithMessage, WithMessages, RequestVoteRequests
<1> QED BY <1>receive, <1>other

LEMMA SuccessfulResponseRecipientWonNext ==
    /\ MsgTypeOK
    /\ AppendRequestSenderWonInv
    /\ SuccessfulResponseRecipientWonInv
    /\ [Next]_vars
    => SuccessfulResponseRecipientWonInv'
<1> SUFFICES ASSUME MsgTypeOK, AppendRequestSenderWonInv,
                    SuccessfulResponseRecipientWonInv, [Next]_vars,
                    NEW response \in messages',
                    response.mtype = AppendEntriesResponse, response.msuccess
             PROVE Won(response.mdest, response.mterm)'
    BY DEF SuccessfulResponseRecipientWonInv
<1>old. CASE response \in messages
    BY <1>old, NextWonMonotonicShape DEF SuccessfulResponseRecipientWonInv
<1>new. CASE response \notin messages
    <2> PICK request \in AppendRequests:
            /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
            /\ response.mdest = request.msource
            /\ response.mterm = request.mterm
        BY <1>new, NextNewSuccessfulAppendResponseShape
    <2> QED BY NextWonMonotonicShape DEF AppendRequestSenderWonInv
<1> QED BY <1>old, <1>new

LEMMA HistoricalHigherElectionExcludesUncreatedEntry ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ ResponseIndexBound
    /\ GrantTermBoundInv
    /\ SuccessfulResponseRecipientWonInv
    /\ WonUniqueInv
    /\ ActiveLeaderWonInv
    => \A leader, candidate \in Server: \A term, index \in Nat:
        /\ state[leader] = Leader
        /\ Won(candidate, term)
        /\ term <= currentTerm[candidate]
        /\ currentTerm[leader] < term
        /\ Len(log[leader]) < index
        => ~Blocking(ClusterMightAgree(index, currentTerm[leader]))
<1> SUFFICES ASSUME NEW leader \in Server, NEW candidate \in Server,
                    NEW term \in Nat, NEW index \in Nat, MsgTypeOK, ServerVarsTypeOK, LogVarsTypeOK,
                    ResponseIndexBound, GrantTermBoundInv,
                    WonUniqueInv, ActiveLeaderWonInv,
                    SuccessfulResponseRecipientWonInv, state[leader] = Leader,
                    Won(candidate, term), term <= currentTerm[candidate],
                    currentTerm[leader] < term, Len(log[leader]) < index,
                    Blocking(ClusterMightAgree(index, currentTerm[leader]))
             PROVE FALSE
    OBVIOUS
<1>leaderWon. Won(leader, currentTerm[leader]) BY DEF ActiveLeaderWonInv
<1> PICK quorum \in Quorum: \A voter \in quorum: VoteFor(voter, candidate, term)
    BY DEF Won
<1>intersection. quorum \cap ClusterMightAgree(index, currentTerm[leader]) # {}
    BY BlockingIntersectsQuorum DEF Blocking
<1> PICK voter \in quorum \cap ClusterMightAgree(index, currentTerm[leader]): TRUE
    BY <1>intersection
<1>types. /\ voter \in Server /\ currentTerm[voter] \in Nat
            /\ currentTerm[leader] \in Nat /\ Len(log[leader]) \in Nat
    BY LenProperties
    DEF ClusterMightAgree, ServerVarsTypeOK, LogVarsTypeOK
<1>higher. term <= currentTerm[voter]
    BY <1>types, SMT DEF VoteFor, GrantTermBoundInv
<1>evidence. EntryAgreementEvidence(voter, index, currentTerm[leader])
    BY <1>higher, <1>types, SMT DEF ClusterMightAgree
<1>owner. CASE Won(voter, currentTerm[leader])
    <2>same. voter = leader
        BY <1>owner, <1>leaderWon, <1>types DEF WonUniqueInv
    <2> QED BY <2>same, <1>higher, <1>types, SMT
<1>ack. CASE ~Won(voter, currentTerm[leader])
    <2> PICK response \in messages:
            /\ response.mtype = AppendEntriesResponse /\ response.msuccess
            /\ response.msource = voter /\ response.mterm = currentTerm[leader]
            /\ response.mmatchIndex = index
        BY <1>evidence, <1>ack DEF EntryAgreementEvidence
    <2>recipientWon. Won(response.mdest, currentTerm[leader])
        BY DEF SuccessfulResponseRecipientWonInv
    <2>recipient. response.mdest = leader
        BY <2>recipientWon, <1>leaderWon, <1>types, MessageFieldsTypeOK
        DEF WonUniqueInv, MsgTypeOK
    <2>bound. index <= Len(log[leader])
        BY <2>recipient DEF ResponseIndexBound
    <2> QED BY <2>bound, <1>types, SMT
<1> QED BY <1>owner, <1>ack

LEMMA HistoricalEntryEdgeHasTermOwner ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ LogElectionInv
    /\ MessageElectionInv
    => \A edge \in HistoricalEntryEdges:
        /\ edge.index \in Nat /\ edge.term \in Nat
        /\ \E owner \in Server: TermOwner(owner, edge.term, edge.index)
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, LogElectionInv,
                    MessageElectionInv, NEW edge \in HistoricalEntryEdges
             PROVE /\ edge.index \in Nat /\ edge.term \in Nat
                   /\ \E owner \in Server: TermOwner(owner, edge.term, edge.index)
    OBVIOUS
<1>log. CASE \E server \in Server: \E index \in DOMAIN log[server]:
        edge = LogEntryEdge(log[server], index)
    BY <1>log, LenProperties
    DEF LogVarsTypeOK, LogEntry,
        LogEntryEdge, LogElectionInv
<1>request. CASE \E request \in AppendRequests: \E index \in DOMAIN request.mentries:
        edge = RequestEntryEdge(request, index)
    BY <1>request, MessageFieldsTypeOK, LenProperties, SMT
    DEF MsgTypeOK, LogEntry, AppendRequests,
        RequestEntryEdge, MessageElectionInv
<1> QED BY <1>log, <1>request DEF HistoricalEntryEdges

LEMMA HistoricalEntryKeysTypeOK ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    => \A entry \in HistoricalEntryKeys:
        /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, NEW entry \in HistoricalEntryKeys
             PROVE /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
    OBVIOUS
<1> PICK edge \in HistoricalEntryEdges:
        entry = [index |-> edge.index, term |-> edge.term]
    BY DEF HistoricalEntryKeys
<1>log. CASE \E server \in Server: \E index \in DOMAIN log[server]:
        edge = LogEntryEdge(log[server], index)
    <2> PICK server \in Server: \E index \in DOMAIN log[server]:
            edge = LogEntryEdge(log[server], index)
        BY <1>log
    <2> PICK index \in DOMAIN log[server]: edge = LogEntryEdge(log[server], index)
        OBVIOUS
    <2>type. log[server] \in Seq(LogEntry) BY DEF LogVarsTypeOK
    <2>index. index \in Nat \ {0} BY <2>type, LenProperties
    <2>term. log[server][index].term \in Nat
        BY <2>type, ElementOfSeq DEF LogEntry
    <2> QED BY <2>index, <2>term DEF LogEntryEdge
<1>request. CASE \E request \in AppendRequests: \E offset \in DOMAIN request.mentries:
        edge = RequestEntryEdge(request, offset)
    <2> PICK request \in AppendRequests: \E offset \in DOMAIN request.mentries:
            edge = RequestEntryEdge(request, offset)
        BY <1>request
    <2> PICK offset \in DOMAIN request.mentries: edge = RequestEntryEdge(request, offset)
        OBVIOUS
    <2>types. /\ request.mprevLogIndex \in Nat /\ request.mentries \in Seq(LogEntry)
        BY MessageFieldsTypeOK DEF MsgTypeOK, AppendRequests
    <2>offset. offset \in Nat \ {0} BY <2>types, LenProperties
    <2>index. request.mprevLogIndex + offset \in Nat \ {0}
        BY <2>types, <2>offset, SMT
    <2>term. request.mentries[offset].term \in Nat
        BY <2>types, ElementOfSeq DEF LogEntry
    <2> QED BY <2>index, <2>term DEF RequestEntryEdge
<1> QED BY <1>log, <1>request DEF HistoricalEntryEdges

LEMMA HistoricalEntryKeyHasWinner ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ LogElectionInv
    /\ MessageElectionInv
    => \A entry \in HistoricalEntryKeys:
        /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
        /\ \E owner \in Server: TermOwner(owner, entry.term, entry.index)
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, LogElectionInv,
                    MessageElectionInv, NEW entry \in HistoricalEntryKeys
             PROVE /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
                   /\ \E owner \in Server: TermOwner(owner, entry.term, entry.index)
    BY DEF HistoricalEntryKeys
<1> PICK edge \in HistoricalEntryEdges:
        entry = [index |-> edge.index, term |-> edge.term]
    BY DEF HistoricalEntryKeys
<1> QED BY HistoricalEntryKeysTypeOK, HistoricalEntryEdgeHasTermOwner

LEMMA PositiveVoteRequestOriginInit == Init => PositiveVoteRequestOriginInv
    BY DEF Init, PositiveVoteRequestOriginInv

LEMMA PositiveVoteRequestOriginNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ PositiveVoteRequestOriginInv
    /\ MessagesMonotonic
    /\ [Next]_vars
    => PositiveVoteRequestOriginInv'
<1> SUFFICES ASSUME MsgTypeOK, ServerVarsTypeOK, PositiveVoteRequestOriginInv,
                    MessagesMonotonic, [Next]_vars,
                    NEW response \in messages',
                    response.mtype = RequestVoteResponse, response.mvoteGranted
             PROVE \E request \in messages':
                       /\ request.mtype = RequestVoteRequest
                       /\ request.msource = response.mdest
                       /\ request.mdest = response.msource
                       /\ request.mterm = response.mterm
    BY DEF PositiveVoteRequestOriginInv
<1> USE MessageFieldsTypeOK DEF MsgTypeOK, ServerVarsTypeOK
<1>old. CASE response \in messages
    BY <1>old DEF MessagesMonotonic, PositiveVoteRequestOriginInv
<1>new. CASE response \notin messages
    <2> PICK request \in messages:
            /\ request.mtype = RequestVoteRequest
            /\ request.msource = response.mdest
            /\ request.mdest = response.msource
            /\ request.mterm = response.mterm
        BY <1>new, NextNewPositiveVoteResponseShape
    <2>present. request \in messages' BY DEF MessagesMonotonic
    <2> QED BY <2>present
<1> QED BY <1>old, <1>new

LEMMA CandidateSnapshotInit == Init => CandidateRequestSnapshotInv
    BY DEF Init, InitServerVars, CandidateRequestSnapshotInv

LEMMA CandidateSnapshotNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ SendInvariant
    /\ CandidateRequestSnapshotInv
    /\ [Next]_vars
    => CandidateRequestSnapshotInv'
<1> SUFFICES ASSUME MsgTypeOK, ServerVarsTypeOK, LogVarsTypeOK,
                    SendInvariant, CandidateRequestSnapshotInv, [Next]_vars,
                    NEW candidate \in Server, NEW request \in messages',
                    state'[candidate] = Candidate,
                    request.mtype = RequestVoteRequest,
                    request.msource = candidate,
                    request.mterm = currentTerm'[candidate]
             PROVE /\ request.mlastLogTerm = LastTerm(log'[candidate])
                   /\ request.mlastLogIndex = Len(log'[candidate])
    BY DEF CandidateRequestSnapshotInv
<1>types. /\ currentTerm \in [Server -> Nat] /\ log \in [Server -> Seq(LogEntry)]
            /\ state \in [Server -> {Follower, Candidate, Leader}]
    BY DEF ServerVarsTypeOK, LogVarsTypeOK
<1>timeout. CASE \E server \in Server: Timeout(server)
    <2> PICK server \in Server: Timeout(server) BY <1>timeout
    <2>same. CASE server = candidate
        <3>old. request \notin messages
            BY <2>same, <1>types, MessageFieldsTypeOK, SMT
            DEF Timeout, MsgTypeOK, SendInvariant
        <3> QED BY <3>old, <2>same
            DEF Timeout, RequestVoteRequests, WithMessages
    <2>other. CASE server # candidate
        BY <2>other, <1>types
        DEF Timeout, CandidateRequestSnapshotInv, RequestVoteRequests, WithMessages
    <2> QED BY <2>same, <2>other
<1>client. CASE \E server \in Server, value \in Value: ClientRequest(server, value)
    BY <1>client, <1>types
    DEF ClientRequest, CandidateRequestSnapshotInv
<1>append. CASE \E m \in messages:
        m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
    <2> PICK m \in messages:
        m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        BY <1>append
    <2>same. CASE m.mdest = candidate
        BY <2>same, <1>types
        DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages,
            CandidateRequestSnapshotInv
    <2>other. CASE m.mdest # candidate
        BY <2>other, <1>types
        DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages,
            CandidateRequestSnapshotInv
    <2> QED BY <2>same, <2>other
<1>other. CASE /\ ~(\E server \in Server: Timeout(server))
                 /\ ~(\E server \in Server, value \in Value: ClientRequest(server, value))
                 /\ ~(\E m \in messages:
                        m.mtype = AppendEntriesRequest /\
                        HandleAppendEntriesRequest(m.mdest, m.msource, m))
    BY <1>other, <1>types, MessageFieldsTypeOK
    DEF CandidateRequestSnapshotInv, Next, vars, Restart, BecomeLeader,
        AdvanceCommitIndex, AppendEntries, AppendEntriesMessage, LeaderStepDown,
        Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesResponse,
        Send, WithMessage, WithMessages
<1> QED BY <1>timeout, <1>client, <1>append, <1>other

LEMMA VoteRequestsUniformInit == Init => VoteRequestsUniformInv
    BY DEF Init, VoteRequestsUniformInv

LEMMA VoteRequestsUniformNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ SendInvariant
    /\ VoteRequestsUniformInv
    /\ [Next]_vars
    => VoteRequestsUniformInv'
<1> SUFFICES ASSUME MsgTypeOK, ServerVarsTypeOK, SendInvariant, VoteRequestsUniformInv, [Next]_vars
             PROVE VoteRequestsUniformInv'
    OBVIOUS
<1> USE MessageFieldsTypeOK DEF MsgTypeOK, ServerVarsTypeOK
<1>timeout. CASE \E server \in Server: Timeout(server)
    <2> PICK server \in Server: Timeout(server) BY <1>timeout
    <2> QED BY MessageFieldsTypeOK
        DEF SendInvariant, VoteRequestsUniformInv, Timeout, RequestVoteRequests, WithMessages
<1>other. CASE ~(\E server \in Server: Timeout(server))
    <2>requestSubset.
        {request \in messages': request.mtype = RequestVoteRequest}
            \subseteq {request \in messages: request.mtype = RequestVoteRequest}
        <3>receive. CASE \E m \in messages: Receive(m)
            <4> PICK m \in messages: Receive(m) BY <3>receive
            <4> QED BY DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                    HandleRequestVoteResponse, HandleAppendEntriesRequest,
                    HandleAppendEntriesResponse, Send, WithMessage, WithMessages
        <3>other. CASE ~(\E m \in messages: Receive(m))
            <4>append. CASE \E leader, recipient \in Server: AppendEntries(leader, recipient)
                BY <4>append
                DEF AppendEntries, AppendEntriesMessage, Send, WithMessage, WithMessages
            <4>other. CASE ~(\E leader, recipient \in Server: AppendEntries(leader, recipient))
                <5>frame. messages' = messages
                    BY <3>other, <1>other, <4>other
                    DEF Next, vars, Timeout,
                        Restart, BecomeLeader, ClientRequest, AdvanceCommitIndex, LeaderStepDown
                <5> QED BY <5>frame
            <4> QED BY <4>append, <4>other
        <3> QED BY <3>receive, <3>other
    <2> QED BY <2>requestSubset DEF VoteRequestsUniformInv
<1> QED BY <1>timeout, <1>other

LEMMA ExistingKeyPotentialAgreementCannotGrow ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ WonUniqueInv'
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => \A entry \in HistoricalEntryKeys:
            ClusterMightAgree(entry.index, entry.term)' \subseteq
                ClusterMightAgree(entry.index, entry.term)
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, ServerVarsTypeOK,
                    ServerVarsTypeOK', LogElectionInv, MessageElectionInv,
                    CurrentTermMonotonic,
                    WonUniqueInv', [Next]_vars,
                    NEW entry \in HistoricalEntryKeys,
                    NEW server \in ClusterMightAgree(entry.index, entry.term)'
             PROVE server \in ClusterMightAgree(entry.index, entry.term)
    OBVIOUS
<1>types. /\ server \in Server /\ entry.term \in Nat
            /\ currentTerm[server] \in Nat /\ currentTerm'[server] \in Nat
    BY HistoricalEntryKeyHasWinner
    DEF ClusterMightAgree, ServerVarsTypeOK
<1>low. CASE currentTerm'[server] <= entry.term
    BY <1>low, <1>types, SMT
    DEF ClusterMightAgree, CurrentTermMonotonic
<1>old. CASE EntryAgreementEvidence(server, entry.index, entry.term)
    BY <1>old DEF ClusterMightAgree
<1>new. CASE /\ currentTerm'[server] > entry.term
                 /\ ~EntryAgreementEvidence(server, entry.index, entry.term)
    <2>evidence. EntryAgreementEvidence(server, entry.index, entry.term)'
        BY <1>new, <1>types, SMT DEF ClusterMightAgree
    <2>owner. CASE Won(server, entry.term)'
        <3> PICK owner \in Server: TermOwner(owner, entry.term, entry.index)
            BY HistoricalEntryKeyHasWinner
        <3>won. Won(owner, entry.term)' BY NextWonMonotonicShape DEF TermOwner
        <3>same. owner = server
            BY <1>types, <3>won, <2>owner
            DEF WonUniqueInv
        <3> QED BY <3>same, <1>new DEF TermOwner, EntryAgreementEvidence
    <2>ack. CASE ~Won(server, entry.term)'
        <3> PICK response \in messages' \ messages:
                /\ response.mtype = AppendEntriesResponse /\ response.msuccess
                /\ response.msource = server /\ response.mterm = entry.term
                /\ response.mmatchIndex = entry.index
            BY <2>ack, <2>evidence, <1>new DEF EntryAgreementEvidence
        <3> PICK request \in AppendRequests:
                /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                /\ response.mdest = request.msource /\ response.mterm = request.mterm
            BY NextNewSuccessfulAppendResponseShape
        <3>term. currentTerm[server] = entry.term
            BY MessageFieldsTypeOK
            DEF AppendRequests, MsgTypeOK,
                HandleAppendEntriesRequest, Send, WithMessage, WithMessages
        <3> QED BY <3>term, <1>types, SMT DEF ClusterMightAgree
    <2> QED BY <2>owner, <2>ack
<1> QED BY <1>low, <1>old, <1>new, <1>types, SMT

LEMMA ExistingHistoricalKeysCannotBecomeEligible ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ WonUniqueInv'
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => ClusterAgreeCandidateEntries' \cap HistoricalEntryKeys
            \subseteq ClusterAgreeCandidateEntries
    BY ExistingKeyPotentialAgreementCannotGrow, BlockingSuperset
    DEF ClusterAgreeCandidateEntries, ClusterMightAgree

LEMMA FreshCandidateEntryOriginNext ==
    ASSUME
        LogVarsTypeOK,
        MsgTypeOK,
        ServerVarsTypeOK,
        LeaderVarsTypeOK,
        AppendRequestRootTerm,
        [Next]_vars,
        NEW entry \in ClusterAgreeCandidateEntries' \ HistoricalEntryKeys
    PROVE \E leader \in Server, value \in Value:
        /\ ClientRequest(leader, value)
        /\ entry.index = Len(log[leader]) + 1
        /\ entry.term = currentTerm[leader]
        /\ entry = [index |-> Len(log[leader]) + 1,
                     term |-> currentTerm[leader]]
<1>client. \E leader \in Server, value \in Value: ClientRequest(leader, value)
    BY AppendEntriesHistoricalEntryEdgesShape, HandleAppendEntriesRequestHistoricalEntryEdgesShape, NextOtherHistoricalEntryEdgesShape
    DEF ClusterAgreeCandidateEntries, HistoricalEntryKeys
<1> PICK leader \in Server, value \in Value: ClientRequest(leader, value)
    BY <1>client
<1> DEFINE edge == LogEntryEdge(log'[leader], Len(log[leader]) + 1)
<1>key. entry = [index |-> edge.index, term |-> edge.term]
    BY ClientRequestHistoricalEntryEdgesShape
    DEF ClusterAgreeCandidateEntries, HistoricalEntryKeys, edge
<1>types. /\ log[leader] \in Seq(LogEntry) /\ Len(log[leader]) \in Nat
            /\ currentTerm[leader] \in Nat
    BY LenProperties
    DEF LogVarsTypeOK, ServerVarsTypeOK
<1>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
    BY <1>types DEF LogEntry
<1>clientLog. log'[leader] = Append(log[leader],
        [term |-> currentTerm[leader], value |-> value])
    BY <1>types
    DEF LogVarsTypeOK, ClientRequest
<1>shape. /\ edge.index = Len(log[leader]) + 1 /\ edge.term = currentTerm[leader]
    BY <1>types, <1>newEntry, <1>clientLog, AppendProperties
    DEF edge, LogEntryEdge
<1> QED BY <1>key, <1>shape

LEMMA AppendSenderNotCandidateInit == Init => AppendRequestSenderNotCandidateInv
    BY DEF Init, AppendRequests, AppendRequestSenderNotCandidateInv

LEMMA AppendSenderNotCandidateNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ SendInvariant
    /\ AppendRequestSenderNotCandidateInv
    /\ [Next]_vars
    => AppendRequestSenderNotCandidateInv'
<1> SUFFICES ASSUME MsgTypeOK, ServerVarsTypeOK, SendInvariant, AppendRequestSenderNotCandidateInv, [Next]_vars,
                    NEW request \in AppendRequests',
                    request.mterm = currentTerm'[request.msource]
             PROVE state'[request.msource] # Candidate
    BY DEF AppendRequestSenderNotCandidateInv
<1>new. CASE request \notin messages
    BY <1>new, NextNewAppendRequestShape
       DEF AppendRequests, AppendEntries, AppendEntriesMessage
<1>old. CASE request \in messages
    <2>types. /\ request.msource \in Server /\ request.mterm \in Nat
                 /\ currentTerm \in [Server -> Nat]
                 /\ state \in [Server -> {Follower, Candidate, Leader}]
        BY <1>old, MessageFieldsTypeOK
        DEF AppendRequests, MsgTypeOK, ServerVarsTypeOK
    <2>request. request \in AppendRequests BY <1>old DEF AppendRequests
    <2>bound. request.mterm <= currentTerm[request.msource]
        BY <1>old DEF SendInvariant
    <2>before.
        request.mterm = currentTerm[request.msource] => state[request.msource] # Candidate
        BY <2>request DEF AppendRequestSenderNotCandidateInv
    <2>timeout. CASE \E server \in Server: Timeout(server)
        <3> PICK server \in Server: Timeout(server) BY <2>timeout
        <3>same. CASE server = request.msource
            <4>term. currentTerm'[request.msource] = currentTerm[request.msource] + 1
                BY <3>same, <2>types DEF Timeout
            <4> QED BY <4>term, <2>bound, <2>types, SMT
        <3>other. CASE server # request.msource
            BY <3>other, <2>types, <2>before DEF Timeout
        <3> QED BY <3>same, <3>other
    <2>other. CASE ~(\E server \in Server: Timeout(server))
        <3>receive. CASE \E m \in messages: Receive(m)
            <4> PICK m \in messages: Receive(m) BY <3>receive
            <4> QED BY <2>before, <2>types, MessageFieldsTypeOK
                DEF MsgTypeOK, Receive, UpdateTerm,
                    HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
                    HandleAppendEntriesRequest, HandleAppendEntriesResponse,
                    AppendRequestSenderNotCandidateInv, AppendRequests
        <3>other. CASE ~(\E m \in messages: Receive(m))
            BY <3>other, <2>other, <2>types, <2>before
            DEF Next, vars, Timeout, Restart, BecomeLeader, ClientRequest,
                AdvanceCommitIndex, AppendEntries, LeaderStepDown
        <3> QED BY <3>receive, <3>other
    <2> QED BY <2>timeout, <2>other
<1> QED BY <1>new, <1>old

LEMMA ActiveAppendSnapshotInit == Init => ActiveAppendRequestSnapshotInv
    BY DEF Init, ActiveAppendRequestSnapshotInv, AppendRequests

LEMMA ActiveAppendSnapshotNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK /\ MsgTypeOK'
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ RequestIndexBound
    /\ SendInvariant
    /\ AppendRequestSenderNotCandidateInv
    /\ ActiveAppendRequestSnapshotInv
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => ActiveAppendRequestSnapshotInv'
<1> SUFFICES ASSUME MsgTypeOK, MsgTypeOK', ServerVarsTypeOK,
                    LogVarsTypeOK, LeaderVarsTypeOK, SendInvariant,
                    RequestIndexBound, AppendRequestSenderNotCandidateInv, ActiveAppendRequestSnapshotInv,
                    CurrentTermMonotonic, [Next]_vars,
                    NEW request \in AppendRequests',
                    currentTerm'[request.msource] = request.mterm,
                    state'[request.msource] = Leader
             PROVE /\ request.mprevLogIndex > 0 =>
                          log'[request.msource][request.mprevLogIndex].term = request.mprevLogTerm
                   /\ \A offset \in DOMAIN request.mentries:
                          request.mentries[offset] =
                              log'[request.msource][request.mprevLogIndex + offset]
    BY DEF ActiveAppendRequestSnapshotInv
<1>types. /\ request.msource \in Server /\ request.mterm \in Nat
            /\ request.mprevLogIndex \in Nat /\ request.mentries \in Seq(LogEntry)
            /\ currentTerm \in [Server -> Nat] /\ state \in [Server -> {Follower, Candidate, Leader}]
            /\ log \in [Server -> Seq(LogEntry)]
    BY MessageFieldsTypeOK
    DEF AppendRequests, MsgTypeOK, ServerVarsTypeOK, LogVarsTypeOK
<1>new. CASE request \notin messages
    <2>send. /\ request.msource \in Server /\ request.mdest \in Server
              /\ AppendEntries(request.msource, request.mdest)
              /\ request = AppendEntriesMessage(request.msource, request.mdest)
        BY <1>new, NextNewAppendRequestShape, MessageFieldsTypeOK DEF AppendRequests, MsgTypeOK
    <2>frame. log' = log BY <2>send DEF AppendEntries
    <2> QED BY ONLY <2>send, <2>frame, LogVarsTypeOK, LeaderVarsTypeOK,
        AppendEntriesSenderSnapshot, SMT
<1>old. CASE request \in messages
    <2>before. /\ currentTerm[request.msource] = request.mterm
                 /\ state[request.msource] = Leader
        <3>term. currentTerm[request.msource] = request.mterm
            BY <1>old, <1>types, SMT
            DEF SendInvariant, CurrentTermMonotonic
        <3>notElected. ~BecomeLeader(request.msource)
            BY <1>old, <1>types
            DEF AppendRequestSenderNotCandidateInv,
                AppendRequests, BecomeLeader
        <3>leader. state[request.msource] = Leader
            <4>receive. CASE \E m \in messages: Receive(m)
                <5> PICK m \in messages: Receive(m) BY <4>receive
                <5> QED BY <3>term, <1>types, MessageFieldsTypeOK
                    DEF MsgTypeOK,
                        Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                        HandleRequestVoteResponse, HandleAppendEntriesRequest, HandleAppendEntriesResponse
            <4>other. CASE ~(\E m \in messages: Receive(m))
                BY <4>other, <3>notElected, <3>term, <1>types
                DEF Next, vars, Restart, Timeout, BecomeLeader, ClientRequest,
                    AdvanceCommitIndex, AppendEntries, LeaderStepDown
            <4> QED BY <4>receive, <4>other
        <3> QED BY <3>term, <3>leader
    <2>snapshot.
        /\ request.mprevLogIndex > 0 =>
               log[request.msource][request.mprevLogIndex].term = request.mprevLogTerm
        /\ \A offset \in DOMAIN request.mentries:
               request.mentries[offset] = log[request.msource][request.mprevLogIndex + offset]
        BY <1>old, <2>before DEF ActiveAppendRequestSnapshotInv, AppendRequests
    <2>client. CASE \E leader \in Server, value \in Value: ClientRequest(leader, value)
        <3> PICK leader \in Server, value \in Value: ClientRequest(leader, value)
            BY <2>client
        <3>same. CASE leader = request.msource
            <4>term. request.mterm = currentTerm[request.msource] BY <2>before
            <4>bound.
                request.mprevLogIndex + Len(request.mentries) <= Len(log[leader])
                BY <1>old, <4>term, <3>same, <2>before
                DEF AppendRequests, RequestIndexBound
            <4>lengths. /\ Len(request.mentries) \in Nat /\ Len(log[leader]) \in Nat
                BY <1>types, LenProperties
            <4>previousBound. request.mprevLogIndex <= Len(log[leader])
                BY <1>types, <4>lengths, <4>bound, SMT
            <4>offsetBound. \A offset \in DOMAIN request.mentries:
                request.mprevLogIndex + offset <= Len(log[leader])
                BY <1>types, <4>lengths, <4>bound, LenProperties, SMT
            <4>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
                BY <1>types DEF LogEntry
            <4>retained. \A index \in DOMAIN log[leader]:
                log'[leader][index] = log[leader][index]
                BY <1>types, <4>newEntry, AppendProperties
                DEF ClientRequest, LogVarsTypeOK
            <4> QED BY <3>same, <1>types, <2>snapshot, <4>previousBound,
                <4>offsetBound, <4>retained, LenProperties, SMT
        <3>other. CASE leader # request.msource
            BY <3>other, <1>types, <2>snapshot DEF ClientRequest
        <3> QED BY <3>same, <3>other
    <2>other. CASE ~(\E leader \in Server, value \in Value: ClientRequest(leader, value))
        <3>frame. log'[request.msource] = log[request.msource]
            <4>receive. CASE \E m \in messages: Receive(m)
                <5> PICK m \in messages: Receive(m) BY <4>receive
                <5> QED BY <2>before, <1>types, MessageFieldsTypeOK
                    DEF MsgTypeOK,
                        Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                        HandleRequestVoteResponse, HandleAppendEntriesRequest, HandleAppendEntriesResponse
            <4>other. CASE ~(\E m \in messages: Receive(m))
                BY <4>other, <2>other, <1>types
                DEF Next, vars, Timeout, ClientRequest, Restart, BecomeLeader,
                    AdvanceCommitIndex, AppendEntries, LeaderStepDown
            <4> QED BY <4>receive, <4>other
        <3> QED BY <3>frame, <2>snapshot
    <2> QED BY <2>client, <2>other
<1> QED BY <1>new, <1>old

LEMMA FreshClientKeyHasNoLaterHistoricalEntry ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ ResponseIndexBound
    /\ GrantTermBoundInv
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ SuccessfulResponseRecipientWonInv
    /\ WonUniqueInv
    /\ ActiveLeaderWonInv
    => \A leader \in Server: \A value \in Value:
        /\ ClientRequest(leader, value)
        /\ Blocking(ClusterMightAgree(Len(log[leader]) + 1, currentTerm[leader]))
        => \A edge \in HistoricalEntryEdges: edge.term <= currentTerm[leader]
<1> SUFFICES ASSUME NEW leader \in Server, NEW value \in Value,
                    MsgTypeOK, ServerVarsTypeOK, LogVarsTypeOK,
                    ResponseIndexBound, GrantTermBoundInv, LogElectionInv,
                    MessageElectionInv, SuccessfulResponseRecipientWonInv,
                    WonUniqueInv, ActiveLeaderWonInv,
                    ClientRequest(leader, value),
                    Blocking(ClusterMightAgree(Len(log[leader]) + 1, currentTerm[leader])),
                    NEW edge \in HistoricalEntryEdges,
                    edge.term > currentTerm[leader]
             PROVE FALSE
    BY HistoricalEntryEdgeHasTermOwner
    DEF ServerVarsTypeOK
<1> PICK owner \in Server: TermOwner(owner, edge.term, edge.index)
    BY HistoricalEntryEdgeHasTermOwner
<1>types. /\ edge.term \in Nat /\ Len(log[leader]) + 1 \in Nat
            /\ Len(log[leader]) < Len(log[leader]) + 1
    BY HistoricalEntryEdgeHasTermOwner, LenProperties, SMT
    DEF LogVarsTypeOK
<1> QED BY <1>types, HistoricalHigherElectionExcludesUncreatedEntry
    DEF ClientRequest, TermOwner

LEMMA FreshClientKeyHasNoLaterHistoricalRequest ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ ResponseIndexBound
    /\ GrantTermBoundInv
    /\ SendInvariant
    /\ SuccessfulResponseRecipientWonInv
    /\ WonUniqueInv
    /\ ActiveLeaderWonInv
    /\ AppendRequestSenderWonInv
    => \A leader \in Server: \A value \in Value:
        /\ ClientRequest(leader, value)
        /\ Blocking(ClusterMightAgree(Len(log[leader]) + 1, currentTerm[leader]))
        => \A request \in AppendRequests: request.mterm <= currentTerm[leader]
<1> SUFFICES ASSUME NEW leader \in Server, NEW value \in Value,
                    MsgTypeOK, ServerVarsTypeOK, LogVarsTypeOK,
                    ResponseIndexBound, GrantTermBoundInv, SendInvariant, SuccessfulResponseRecipientWonInv,
                    WonUniqueInv, ActiveLeaderWonInv,
                    AppendRequestSenderWonInv, ClientRequest(leader, value),
                    Blocking(ClusterMightAgree(Len(log[leader]) + 1, currentTerm[leader])),
                    NEW request \in AppendRequests,
                    request.mterm > currentTerm[leader]
             PROVE FALSE
    BY MessageFieldsTypeOK
    DEF AppendRequests, MsgTypeOK, ServerVarsTypeOK
<1>types. /\ request.msource \in Server /\ request.mterm \in Nat
            /\ Len(log[leader]) + 1 \in Nat
            /\ Len(log[leader]) < Len(log[leader]) + 1
    BY MessageFieldsTypeOK, LenProperties, SMT
    DEF AppendRequests, MsgTypeOK, LogVarsTypeOK
<1> QED BY <1>types, HistoricalHigherElectionExcludesUncreatedEntry
    DEF AppendRequests, ClientRequest, AppendRequestSenderWonInv,
        SendInvariant

LEMMA ActiveLeaderHistoricalSameTermSnapshot ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ EntryEdgeConsistency
    /\ ActiveLeaderTermIndexInv
    => \A leader \in Server: \A edge \in HistoricalEntryEdges:
        /\ state[leader] = Leader
        /\ edge.term = currentTerm[leader]
        => /\ edge.index \in DOMAIN log[leader]
           /\ edge.previous = LogEntryEdge(log[leader], edge.index).previous
           /\ edge.entry = log[leader][edge.index]
<1> SUFFICES ASSUME NEW leader \in Server, NEW edge \in HistoricalEntryEdges,
                    LogVarsTypeOK, MsgTypeOK, LogElectionInv,
                    MessageElectionInv, EntryEdgeConsistency, ActiveLeaderTermIndexInv,
                    state[leader] = Leader, edge.term = currentTerm[leader]
             PROVE /\ edge.index \in DOMAIN log[leader]
                   /\ edge.previous = LogEntryEdge(log[leader], edge.index).previous
                   /\ edge.entry = log[leader][edge.index]
    OBVIOUS
<1>owner. \E owner \in Server: TermOwner(owner, edge.term, edge.index)
    BY HistoricalEntryEdgeHasTermOwner
<1>entry. /\ edge.index \in DOMAIN log[leader]
             /\ log[leader][edge.index].term = edge.term
    BY <1>owner DEF ActiveLeaderTermIndexInv, LogHasTermAt
<1>copy. LogEntryEdge(log[leader], edge.index) \in HistoricalEntryEdges
    BY <1>entry DEF HistoricalEntryEdges
<1>types. /\ edge.index \in Nat /\ edge.term \in Nat
    BY HistoricalEntryEdgeHasTermOwner
<1>consistent.
    /\ edge.previous = LogEntryEdge(log[leader], edge.index).previous
    /\ edge.entry = log[leader][edge.index]
    BY <1>types, <1>entry, <1>copy
    DEF EntryEdgeConsistency, LogEntryEdge
<1> QED BY <1>entry, <1>consistent

LEMMA HistoricalSameTermBoundaryInit == Init => HistoricalSameTermBoundaryInv
    BY DEF Init, InitLogVars, HistoricalSameTermBoundaryInv, HistoricalEntryEdges, AppendRequests

LEMMA HistoricalSameTermBoundaryClient ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LogTermBoundInv
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ EntryEdgeConsistency
    /\ LogTermsMonotonic
    /\ ActiveLeaderTermIndexInv
    /\ HistoricalSameTermBoundaryInv
    => \A leader \in Server: \A value \in Value:
        ClientRequest(leader, value) => HistoricalSameTermBoundaryInv'
<1> SUFFICES ASSUME NEW leader \in Server, NEW value \in Value,
                    MsgTypeOK, ServerVarsTypeOK, LogVarsTypeOK,
                    LogElectionInv, MessageElectionInv, LogTermBoundInv, EntryEdgeConsistency, LogTermsMonotonic,
                    ActiveLeaderTermIndexInv,
                    HistoricalSameTermBoundaryInv, ClientRequest(leader, value),
                    NEW left \in HistoricalEntryEdges', NEW right \in HistoricalEntryEdges',
                    left.term = right.term, left.index < right.index
             PROVE right.previous = right.term
    BY DEF HistoricalSameTermBoundaryInv
<1> DEFINE fresh == LogEntryEdge(log'[leader], Len(log[leader]) + 1)
<1>origin. HistoricalEntryEdges' = HistoricalEntryEdges \cup {fresh}
    BY ClientRequestHistoricalEntryEdgesShape DEF fresh
<1>types. /\ log[leader] \in Seq(LogEntry) /\ Len(log[leader]) \in Nat
            /\ currentTerm[leader] \in Nat
    BY LenProperties DEF LogVarsTypeOK, ServerVarsTypeOK
<1>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
    BY <1>types DEF LogEntry
<1>newTerm. /\ fresh.index = Len(log[leader]) + 1
              /\ fresh.term = currentTerm[leader]
    BY <1>types, <1>newEntry, AppendProperties
    DEF fresh, ClientRequest, LogEntryEdge, LogVarsTypeOK
<1>old. CASE left \in HistoricalEntryEdges /\ right \in HistoricalEntryEdges
    BY <1>old DEF HistoricalSameTermBoundaryInv
<1>rightNew. CASE left \in HistoricalEntryEdges /\ right = fresh
    <2>leftTerm. left.term = currentTerm[leader]
        BY <1>rightNew, <1>newTerm
    <2>copy.
        /\ left.index \in DOMAIN log[leader]
        /\ left.entry = log[leader][left.index]
        BY <1>rightNew, <2>leftTerm, ActiveLeaderHistoricalSameTermSnapshot
        DEF ClientRequest
    <2>snapshot. /\ left.index \in DOMAIN log[leader]
                   /\ log[leader][left.index].term = currentTerm[leader]
        BY <2>copy, <2>leftTerm
        DEF HistoricalEntryEdges, LogEntryEdge, RequestEntryEdge
    <2>bound. /\ left.index <= Len(log[leader]) /\ Len(log[leader]) > 0
                /\ Len(log[leader]) \in DOMAIN log[leader]
        BY <2>snapshot, <1>types, LenProperties, SMT
    <2>lower. currentTerm[leader] <= log[leader][Len(log[leader])].term
        BY <1>types, <2>snapshot, <2>bound
        DEF LogTermsMonotonic, OrderedLogTerms
    <2>upper. log[leader][Len(log[leader])].term <= currentTerm[leader]
        BY <2>bound DEF LogTermBoundInv
    <2>lastType. log[leader][Len(log[leader])].term \in Nat
        BY <1>types, <2>bound, ElementOfSeq DEF LogEntry
    <2>term. log[leader][Len(log[leader])].term = currentTerm[leader]
        BY <2>lower, <2>upper, <2>lastType, <1>types, SMT
    <2>retained.
        log'[leader][Len(log[leader])] = log[leader][Len(log[leader])]
        BY <1>types, <1>newEntry, <2>bound, AppendProperties
        DEF ClientRequest, LogVarsTypeOK
    <2> QED BY <1>rightNew, <1>newTerm, <1>types, <2>bound, <2>term, <2>retained, SMT
        DEF fresh, LogEntryEdge
<1>leftNew. CASE left = fresh /\ right \in HistoricalEntryEdges
    <2>snapshot. right.index \in DOMAIN log[leader]
        BY <1>leftNew, <1>newTerm, ActiveLeaderHistoricalSameTermSnapshot DEF ClientRequest
    <2> QED BY <2>snapshot, <1>leftNew, <1>newTerm, <1>types, LenProperties, SMT
<1>both. CASE left = fresh /\ right = fresh
    BY <1>both, <1>newTerm, <1>types, SMT
<1> QED BY <1>origin, <1>old, <1>rightNew, <1>leftNew, <1>both

LEMMA HistoricalSameTermBoundaryNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ LogTermBoundInv
    /\ AppendRequestRootTerm
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ EntryEdgeConsistency
    /\ LogTermsMonotonic
    /\ ActiveLeaderTermIndexInv
    /\ HistoricalSameTermBoundaryInv
    /\ [Next]_vars
    => HistoricalSameTermBoundaryInv'
<1>client. CASE \E leader \in Server, value \in Value: ClientRequest(leader, value)
    BY <1>client, HistoricalSameTermBoundaryClient
<1>send. CASE \E leader, recipient \in Server: AppendEntries(leader, recipient)
    BY <1>send, AppendEntriesHistoricalEntryEdgesShape DEF HistoricalSameTermBoundaryInv
<1>receive. CASE \E request \in messages:
        request.mtype = AppendEntriesRequest /\
        HandleAppendEntriesRequest(request.mdest, request.msource, request)
    BY <1>receive, HandleAppendEntriesRequestHistoricalEntryEdgesShape DEF HistoricalSameTermBoundaryInv
<1>other. CASE
    /\ ~(\E leader \in Server, value \in Value: ClientRequest(leader, value))
    /\ ~(\E leader, recipient \in Server: AppendEntries(leader, recipient))
    /\ ~(\E request \in messages:
        request.mtype = AppendEntriesRequest /\
        HandleAppendEntriesRequest(request.mdest, request.msource, request))
    BY <1>other, NextOtherHistoricalEntryEdgesShape DEF HistoricalSameTermBoundaryInv
<1> QED BY <1>client, <1>send, <1>receive, <1>other

LEMMA HistoricalNewerBoundaryInit == Init => HistoricalNewerEntryBoundaryInv
    BY Isa DEF Init, InitLogVars, HistoricalNewerEntryBoundaryInv,
        HistoricalEntryEdges, HistoricalEntryKeys, ClusterAgreeCandidateEntries, AppendRequests

LEMMA HistoricalNewerBoundaryClient ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ ResponseIndexBound
    /\ GrantTermBoundInv
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ WonUniqueInv /\ WonUniqueInv'
    /\ SuccessfulResponseRecipientWonInv
    /\ ActiveLeaderWonInv
    /\ LogTermsMonotonic
    /\ LeaderCandidateEntryInv
    /\ HistoricalNewerEntryBoundaryInv
    /\ CurrentTermMonotonic
    => \A leader \in Server: \A value \in Value:
        ClientRequest(leader, value) => HistoricalNewerEntryBoundaryInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ServerVarsTypeOK',
                    WonUniqueInv',
                    ResponseIndexBound,
                    GrantTermBoundInv,
                    SuccessfulResponseRecipientWonInv,
                    WonUniqueInv,
                    ActiveLeaderWonInv,
                    LogTermsMonotonic,
                    LeaderCandidateEntryInv,
                    HistoricalNewerEntryBoundaryInv,
                    CurrentTermMonotonic,
                    NEW leader \in Server,
                    NEW value \in Value,
                    ClientRequest(leader, value),
                    NEW edge \in HistoricalEntryEdges',
                    NEW entry \in ClusterAgreeCandidateEntries',
                    entry.term < edge.term
             PROVE /\ entry.index < edge.index /\ entry.term <= edge.previous
    BY DEF HistoricalNewerEntryBoundaryInv
<1> DEFINE fresh == LogEntryEdge(log'[leader], Len(log[leader]) + 1)
<1>origin. HistoricalEntryEdges' = HistoricalEntryEdges \cup {fresh}
    BY ClientRequestHistoricalEntryEdgesShape DEF fresh
<1>freshKey. /\ fresh.index = Len(log[leader]) + 1 /\ fresh.term = currentTerm[leader]
    BY LenProperties, AppendProperties
    DEF fresh, ClientRequest, LogVarsTypeOK, ServerVarsTypeOK, LogEntry, LogEntryEdge
<1>types. /\ log[leader] \in Seq(LogEntry) /\ Len(log[leader]) \in Nat
            /\ currentTerm[leader] \in Nat
            /\ entry.index \in Nat \ {0} /\ entry.term \in Nat /\ edge.term \in Nat
            /\ [term |-> currentTerm[leader], value |-> value] \in LogEntry
    BY <1>origin, <1>freshKey, HistoricalEntryKeysTypeOK,
        HistoricalEntryEdgeHasTermOwner, LenProperties
    DEF LogVarsTypeOK, ServerVarsTypeOK, LogEntry,
        ClusterAgreeCandidateEntries, HistoricalEntryKeys
<1>oldKey. CASE entry \in HistoricalEntryKeys
    <2>eligible. entry \in ClusterAgreeCandidateEntries
        BY <1>oldKey, ExistingHistoricalKeysCannotBecomeEligible
        DEF Next, vars
    <2>oldEdge. CASE edge \in HistoricalEntryEdges
        BY <2>oldEdge, <2>eligible DEF HistoricalNewerEntryBoundaryInv
    <2>freshEdge. CASE edge = fresh
        <3>copy. LogHasTermAt(leader, entry.term, entry.index)
            BY <2>freshEdge, <2>eligible, <1>freshKey, <1>types, SMT
            DEF LeaderCandidateEntryInv, ClientRequest
        <3>bound. /\ entry.index <= Len(log[leader]) /\ Len(log[leader]) > 0
                  /\ Len(log[leader]) \in DOMAIN log[leader]
            BY <1>types, <3>copy, LenProperties, SMT DEF LogHasTermAt
        <3>term. entry.term <= log[leader][Len(log[leader])].term
            BY <3>copy, <3>bound
            DEF LogTermsMonotonic, OrderedLogTerms, LogHasTermAt
        <3>retained. log'[leader][Len(log[leader])] = log[leader][Len(log[leader])]
            BY <1>types, <3>bound, AppendProperties
            DEF ClientRequest, LogVarsTypeOK
        <3>previous. fresh.previous = log[leader][Len(log[leader])].term
            BY <1>types, <3>bound, <3>retained, SMT
            DEF fresh, LogEntryEdge
        <3> QED BY <2>freshEdge, <1>freshKey, <1>types,
            <3>bound, <3>term, <3>previous, SMT
    <2> QED BY <1>origin, <2>oldEdge, <2>freshEdge
<1>freshEntry. CASE entry \notin HistoricalEntryKeys
    <2>key. entry = [index |-> fresh.index, term |-> fresh.term]
        BY <1>freshEntry, <1>origin
        DEF ClusterAgreeCandidateEntries, HistoricalEntryKeys
    <2>potentialUnchanged.
        \A index, term \in Nat:
            ClusterMightAgree(index, term)' = ClusterMightAgree(index, term)
        BY Isa DEF ClientRequest, ClusterMightAgree, EntryAgreementEvidence, Won, Started, VoteFor, Grant
    <2>quorum. Blocking(ClusterMightAgree(Len(log[leader]) + 1, currentTerm[leader]))
        BY <2>key, <1>freshKey, <1>types, <2>potentialUnchanged
        DEF ClusterAgreeCandidateEntries, Blocking
    <2>noLater. \A old \in HistoricalEntryEdges: old.term <= currentTerm[leader]
        BY <2>quorum, FreshClientKeyHasNoLaterHistoricalEntry 
    <2>edgeOld. CASE edge \in HistoricalEntryEdges
        <3>upper. edge.term <= currentTerm[leader] BY <2>edgeOld, <2>noLater
        <3> QED BY <3>upper, <2>key, <1>freshKey, <1>types, SMT
    <2>edgeNew. CASE edge = fresh
        BY <2>edgeNew, <2>key, <1>freshKey, <1>types, SMT
    <2> QED BY <1>origin, <2>edgeOld, <2>edgeNew
<1> QED BY <1>oldKey, <1>freshEntry

LEMMA HistoricalNewerBoundaryCopiedEdges ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ HistoricalNewerEntryBoundaryInv
    /\ WonUniqueInv'
    /\ CurrentTermMonotonic
    /\ HistoricalEntryEdges' \subseteq HistoricalEntryEdges
    /\ [Next]_vars
    => HistoricalNewerEntryBoundaryInv'
    BY ExistingHistoricalKeysCannotBecomeEligible
    DEF HistoricalNewerEntryBoundaryInv, ClusterAgreeCandidateEntries, HistoricalEntryKeys

LEMMA HistoricalNewerBoundaryNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LeaderVarsTypeOK
    /\ ResponseIndexBound
    /\ GrantTermBoundInv
    /\ AppendRequestRootTerm
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ WonUniqueInv /\ WonUniqueInv'
    /\ SuccessfulResponseRecipientWonInv
    /\ ActiveLeaderWonInv
    /\ LogTermsMonotonic
    /\ LeaderCandidateEntryInv
    /\ HistoricalNewerEntryBoundaryInv
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => HistoricalNewerEntryBoundaryInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ServerVarsTypeOK',
                    WonUniqueInv',
                    ResponseIndexBound,
                    GrantTermBoundInv,
                    SuccessfulResponseRecipientWonInv,
                    WonUniqueInv,
                    ActiveLeaderWonInv,
                    LeaderVarsTypeOK,
                    AppendRequestRootTerm,
                    LogTermsMonotonic,
                    LeaderCandidateEntryInv,
                    HistoricalNewerEntryBoundaryInv,
                    CurrentTermMonotonic,
                    [Next]_vars
             PROVE HistoricalNewerEntryBoundaryInv'
    OBVIOUS
<1>client. CASE \E leader \in Server, value \in Value: ClientRequest(leader, value)
    BY <1>client, HistoricalNewerBoundaryClient
<1>send. CASE \E leader, recipient \in Server: AppendEntries(leader, recipient)
    BY <1>send, AppendEntriesHistoricalEntryEdgesShape, HistoricalNewerBoundaryCopiedEdges
<1>receive. CASE \E request \in messages:
        request.mtype = AppendEntriesRequest /\
        HandleAppendEntriesRequest(request.mdest, request.msource, request)
    <2>edges. HistoricalEntryEdges' \subseteq HistoricalEntryEdges
        BY <1>receive, HandleAppendEntriesRequestHistoricalEntryEdgesShape
    <2> QED BY <2>edges, HistoricalNewerBoundaryCopiedEdges
<1>other. CASE ~(\E leader \in Server, value \in Value: ClientRequest(leader, value)) /\
        ~(\E leader, recipient \in Server: AppendEntries(leader, recipient)) /\
        ~(\E request \in messages:
            request.mtype = AppendEntriesRequest /\
            HandleAppendEntriesRequest(request.mdest, request.msource, request))
    BY <1>other, NextOtherHistoricalEntryEdgesShape, HistoricalNewerBoundaryCopiedEdges
<1> QED BY <1>client, <1>send, <1>receive, <1>other

LEMMA HistoricalSameTermBoundaryImpliesIntervals ==
    /\ LogVarsTypeOK
    /\ HistoricalSameTermBoundaryInv
    => SameTermEntryIntervalsInv
<1> SUFFICES ASSUME LogVarsTypeOK, HistoricalSameTermBoundaryInv,
                    NEW left \in Server, NEW right \in Server,
                    NEW high \in DOMAIN log[left], NEW low \in DOMAIN log[right],
                    low <= high, log[left][high].term = log[right][low].term
             PROVE /\ low \in DOMAIN log[left]
                   /\ log[left][low].term = log[right][low].term
    BY DEF SameTermEntryIntervalsInv
<1>types. /\ log[left] \in Seq(LogEntry) /\ log[right] \in Seq(LogEntry)
            /\ high \in Nat /\ low \in Nat /\ low > 0 /\ high <= Len(log[left])
    BY LenProperties DEF LogVarsTypeOK
<1>domain. low \in DOMAIN log[left] BY <1>types, LenProperties, SMT
<1>rightEdge. LogEntryEdge(log[right], low) \in HistoricalEntryEdges
    BY DEF HistoricalEntryEdges
<1> DEFINE P(distance) == distance <= high - low =>
        log[left][high - distance].term = log[right][low].term
<1>base. P(0) BY <1>types, SMT DEF P
<1>step. \A distance \in Nat: P(distance) => P(distance + 1)
    <2> SUFFICES ASSUME NEW distance \in Nat, P(distance), distance + 1 <= high - low
                 PROVE log[left][high - (distance + 1)].term = log[right][low].term
        BY DEF P
    <2>domain. /\ high - distance \in DOMAIN log[left] /\ low < high - distance
                 /\ high - distance > 1 /\ high - (distance + 1) = high - distance - 1
        BY <1>types, LenProperties, SMT
    <2>term. log[left][high - distance].term = log[right][low].term
        BY <1>types, SMT DEF P
    <2>edge. LogEntryEdge(log[left], high - distance) \in HistoricalEntryEdges
        BY <2>domain DEF HistoricalEntryEdges
    <2>previous.
        LogEntryEdge(log[left], high - distance).previous = log[right][low].term
        BY <1>rightEdge, <2>edge, <2>term, <2>domain
        DEF HistoricalSameTermBoundaryInv, LogEntryEdge
    <2> QED BY <1>types, <2>domain, <2>previous, SMT DEF LogEntryEdge
<1>all. \A distance \in Nat: P(distance) BY <1>base, <1>step, NatInduction, Isa
<1>endpoint. P(high - low) BY <1>all, <1>types, SMT
<1>end. log[left][low].term = log[right][low].term
    BY ONLY <1>endpoint, <1>types, SMT DEF P
<1> QED BY <1>domain, <1>end

LEMMA HistoricalBoundaryImpliesCandidateNewerPrefixes ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ HistoricalNewerEntryBoundaryInv
    /\ HistoricalSameTermBoundaryInv
    => CandidateNewerLogPrefixesInv
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, HistoricalNewerEntryBoundaryInv,
                    HistoricalSameTermBoundaryInv,
                    NEW server \in Server, NEW index \in DOMAIN log[server],
                    NEW entry \in ClusterAgreeCandidateEntries,
                    entry.term < log[server][index].term
             PROVE /\ entry.index <= index
                   /\ LogHasTermAt(server, entry.term, entry.index)
    BY DEF CandidateNewerLogPrefixesInv
<1>types. /\ log[server] \in Seq(LogEntry)
            /\ index \in Nat /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
            /\ index <= Len(log[server])
    BY HistoricalEntryKeysTypeOK, LenProperties
    DEF ClusterAgreeCandidateEntries, LogVarsTypeOK
<1> DEFINE P(distance) ==
    distance \in Nat /\ distance <= index - entry.index =>
        entry.term <= log[server][index - distance].term
<1>base. P(0) BY <1>types, SMT DEF P
<1>step. \A distance \in Nat: P(distance) => P(distance + 1)
    <2> SUFFICES ASSUME NEW distance \in Nat, P(distance),
                        distance + 1 <= index - entry.index
                 PROVE entry.term <= log[server][index - (distance + 1)].term
        BY DEF P
    <2>domain. /\ index - distance \in DOMAIN log[server]
                 /\ entry.index < index - distance
                 /\ index - distance > 1
                 /\ index - (distance + 1) = index - distance - 1
        BY <1>types, LenProperties, SMT
    <2>term. entry.term <= log[server][index - distance].term
        BY <1>types, SMT DEF P
    <2>equal. CASE entry.term = log[server][index - distance].term
        <3>edge. LogEntryEdge(log[server], index - distance) \in HistoricalEntryEdges
            BY <2>domain DEF HistoricalEntryEdges
        <3> PICK old \in HistoricalEntryEdges:
                entry = [index |-> old.index, term |-> old.term]
            BY DEF ClusterAgreeCandidateEntries, HistoricalEntryKeys
        <3>boundary. LogEntryEdge(log[server], index - distance).previous = entry.term
            BY <2>domain, <2>equal, <3>edge, SMT
            DEF HistoricalSameTermBoundaryInv, LogEntryEdge
        <3> QED BY <1>types, <3>boundary, <2>domain, SMT DEF LogEntryEdge
    <2>greater. CASE entry.term < log[server][index - distance].term
        <3>edge. LogEntryEdge(log[server], index - distance) \in HistoricalEntryEdges
            BY <2>domain DEF HistoricalEntryEdges
        <3> QED BY <2>domain, <2>greater, <3>edge
            DEF HistoricalNewerEntryBoundaryInv, LogEntryEdge
    <2> QED BY <2>term, <2>equal, <2>greater, SMT
<1>all. \A distance \in Nat: P(distance)
    BY <1>base, <1>step, NatInduction, Isa
<1>bound. entry.index < index
    BY DEF HistoricalNewerEntryBoundaryInv, HistoricalEntryEdges, LogEntryEdge
<1>end. entry.term <= log[server][entry.index].term
    BY <1>all, <1>bound, <1>types, SMT DEF P
<1>domain. entry.index \in DOMAIN log[server]
    BY <1>bound, <1>types, LenProperties, SMT
<1>edge. LogEntryEdge(log[server], entry.index) \in HistoricalEntryEdges
    BY <1>domain DEF HistoricalEntryEdges
<1>notGreater. ~(entry.term < log[server][entry.index].term)
    BY <1>edge DEF HistoricalNewerEntryBoundaryInv, LogEntryEdge
<1> QED BY <1>bound, <1>domain, <1>end, <1>notGreater, SMT DEF LogHasTermAt

LEMMA LeaderCompletenessInductionImpliesNewLeaderCompleteness ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ GrantTermBoundInv
    /\ CandidateCurrentTermFree
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ ActiveVotesInv
    /\ WonUniqueInv
    /\ PositiveVoteRequestOriginInv
    /\ CandidateRequestSnapshotInv
    /\ CandidateEntryEvidenceRetainedInv
    /\ CandidateNewerLogPrefixesInv
    /\ HistoricalVoteProtectionInv
    /\ SameTermEntryIntervalsInv
    => NewLeaderCandidateEntryCompleteness
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ActiveVotesInv,
                    WonUniqueInv,
                    CandidateCurrentTermFree,
                    PositiveVoteRequestOriginInv,
                    CandidateRequestSnapshotInv,
                    GrantTermBoundInv,
                    CandidateEntryEvidenceRetainedInv,
                    CandidateNewerLogPrefixesInv,
                    HistoricalVoteProtectionInv,
                    SameTermEntryIntervalsInv,
                    NEW leader \in Server,
                    BecomeLeader(leader),
                    NEW entry \in ClusterAgreeCandidateEntries',
                    entry.term <= currentTerm'[leader]
             PROVE /\ entry.index \in DOMAIN log'[leader]
                   /\ log'[leader][entry.index].term = entry.term
    BY DEF NewLeaderCandidateEntryCompleteness, LogHasTermAt
<1>unchanged. /\ ClusterAgreeCandidateEntries' = ClusterAgreeCandidateEntries
                /\ log' = log /\ currentTerm' = currentTerm
    BY Isa DEF BecomeLeader, ClusterAgreeCandidateEntries, HistoricalEntryKeys, HistoricalEntryEdges, AppendRequests, ClusterMightAgree, EntryAgreementEvidence, Won, Started, VoteFor, Grant
<1> SUFFICES ASSUME entry \in ClusterAgreeCandidateEntries,
                    entry.term <= currentTerm[leader],
                    state[leader] = Candidate,
                    votesGranted[leader] \in Quorum
             PROVE /\ entry.index \in DOMAIN log[leader]
                   /\ log[leader][entry.index].term = entry.term
    BY <1>unchanged DEF BecomeLeader
<1>intersection.
        votesGranted[leader] \cap
            ClusterMightAgree(entry.index, entry.term) # {}
    BY BlockingIntersectsQuorum DEF ClusterAgreeCandidateEntries, Blocking
<1> PICK voter \in votesGranted[leader] \cap
        ClusterMightAgree(entry.index, entry.term): TRUE
    BY <1>intersection
<1>types. /\ voter \in Server
          /\ currentTerm[leader] \in Nat
          /\ currentTerm[voter] \in Nat
          /\ entry.term \in Nat
          /\ entry.index \in Nat \ {0}
          /\ log[leader] \in Seq(LogEntry)
          /\ log[voter] \in Seq(LogEntry)
    BY HistoricalEntryKeyHasWinner, LenProperties
    DEF ClusterMightAgree, ClusterAgreeCandidateEntries, HistoricalEntryKeys, ServerVarsTypeOK, LogVarsTypeOK, LogEntry
<1>older. entry.term < currentTerm[leader]
    <2> SUFFICES ASSUME entry.term = currentTerm[leader] PROVE FALSE
        BY <1>types, SMT
    <2> PICK owner \in Server: TermOwner(owner, entry.term, entry.index)
        BY HistoricalEntryKeyHasWinner DEF ClusterAgreeCandidateEntries
    <2>won. Won(leader, currentTerm[leader])
        BY DEF ActiveVotesInv, Won
    <2>owner. owner = leader
        BY <2>won DEF WonUniqueInv, TermOwner, ServerVarsTypeOK
    <2>entry. /\ entry.index \in DOMAIN log[leader]
                 /\ log[leader][entry.index].term = currentTerm[leader]
        BY <2>owner DEF TermOwner, OwnerActive, LogHasTermAt, ServerVarsTypeOK
    <2> QED BY <2>entry DEF CandidateCurrentTermFree
<1>vote. VoteFor(voter, leader, currentTerm[leader])
    BY DEF ActiveVotesInv
<1>self. CASE voter = leader
    <2>evidence. EntryAgreementEvidence(leader, entry.index, entry.term)
        BY <1>self, <1>older, <1>types, SMT DEF ClusterMightAgree
    <2> QED BY <2>evidence
        DEF CandidateEntryEvidenceRetainedInv, LogHasTermAt
<1>other. CASE voter # leader
    <2>grant. Grant(voter, leader, currentTerm[leader])
        BY <1>other, <1>vote DEF VoteFor
    <2>voterTerm. currentTerm[leader] <= currentTerm[voter]
        BY <2>grant, <1>types, SMT
        DEF GrantTermBoundInv
    <2>evidence. EntryAgreementEvidence(voter, entry.index, entry.term)
        BY <1>older, <1>types, <2>voterTerm, SMT DEF ClusterMightAgree
    <2>voterEntry. LogHasTermAt(voter, entry.term, entry.index)
        BY <2>evidence, <1>types
        DEF CandidateEntryEvidenceRetainedInv
    <2> PICK response \in messages:
            /\ response.mtype = RequestVoteResponse
            /\ response.mterm = currentTerm[leader]
            /\ response.mvoteGranted
            /\ response.msource = voter
            /\ response.mdest = leader
        BY <2>grant DEF Grant
    <2> PICK request \in messages:
            /\ request.mtype = RequestVoteRequest
            /\ request.msource = leader
            /\ request.mdest = voter
            /\ request.mterm = currentTerm[leader]
        BY DEF PositiveVoteRequestOriginInv
    <2>covers. VoteRequestCoversEntry(request, entry)
        BY <1>older, <2>grant, <2>evidence
        DEF HistoricalVoteProtectionInv
    <2>snapshot. /\ request.mlastLogTerm = LastTerm(log[leader])
                   /\ request.mlastLogIndex = Len(log[leader])
        BY DEF CandidateRequestSnapshotInv
    <2>newer. CASE request.mlastLogTerm > entry.term
        <3>nonempty. Len(log[leader]) > 0
            BY <1>types, <2>snapshot, <2>newer, SMT DEF LastTerm
        <3>last. Len(log[leader]) \in DOMAIN log[leader]
            BY <1>types, <3>nonempty, LenProperties
        <3>term. entry.term < log[leader][Len(log[leader])].term
            BY <2>snapshot, <2>newer, <3>nonempty DEF LastTerm
        <3> QED BY <3>last, <3>term
            DEF CandidateNewerLogPrefixesInv, LogHasTermAt
    <2>same. CASE /\ request.mlastLogTerm = entry.term
                    /\ request.mlastLogIndex >= entry.index
        <3>nonempty. Len(log[leader]) > 0
            BY <1>types, <2>snapshot, <2>same, SMT DEF LastTerm
        <3>last. Len(log[leader]) \in DOMAIN log[leader]
            BY <1>types, <3>nonempty, LenProperties
        <3>voterIndex. entry.index \in DOMAIN log[voter]
            BY <2>voterEntry DEF LogHasTermAt
        <3>length. entry.index <= Len(log[leader])
            BY <2>snapshot, <2>same
        <3>lastTerm.
            log[leader][Len(log[leader])].term =
                log[voter][entry.index].term
            BY <2>snapshot, <2>same, <2>voterEntry, <3>nonempty
            DEF LastTerm, LogHasTermAt
        <3>candidateEntry.
            /\ entry.index \in DOMAIN log[leader]
            /\ log[leader][entry.index].term = log[voter][entry.index].term
            BY <1>types, <3>last, <3>voterIndex, <3>length, <3>lastTerm, SMT
            DEF SameTermEntryIntervalsInv
        <3> QED BY <3>candidateEntry, <2>voterEntry DEF LogHasTermAt
    <2> QED BY <2>covers, <2>newer, <2>same DEF VoteRequestCoversEntry
<1> QED BY <1>self, <1>other

LEMMA RequestAcknowledgmentAnchorInit == Init => RequestAcknowledgmentAnchorInv
    BY DEF Init, AppendRequests, RequestAcknowledgmentAnchorInv

LEMMA RequestAcknowledgmentAnchorNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK /\ MsgTypeOK'
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ RequestIndexBound
    /\ NextIndexBound
    /\ MatchIndexBelowNextIndex
    /\ AppendRequestRootTerm
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ ActiveLeaderWonInv
    /\ WonUniqueInv
    /\ AppendRequestSenderWonInv
    /\ RequestAcknowledgmentAnchorInv
    /\ [Next]_vars
    => RequestAcknowledgmentAnchorInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    LeaderVarsTypeOK,
                    MsgTypeOK',
                    AppendRequestRootTerm,
                    ActiveLeaderWonInv,
                    WonUniqueInv,
                    AppendRequestSenderWonInv,
                    RequestIndexBound,
                    MatchIndexBelowNextIndex,
                    NextIndexBound,
                    RequestAcknowledgmentAnchorInv,
                    [Next]_vars,
                    NEW request \in AppendRequests',
                    NEW entry \in HistoricalEntryKeys',
                    entry.term = request.mterm,
                    entry.index = request.mprevLogIndex + Len(request.mentries)
             PROVE IF request.mentries = << >>
                   THEN request.mprevLogTerm = entry.term
                   ELSE request.mentries[1].term = entry.term
    BY DEF RequestAcknowledgmentAnchorInv
<1>types. /\ request.msource \in Server /\ request.mterm \in Nat
            /\ request.mprevLogIndex \in Nat /\ request.mentries \in Seq(LogEntry)
            /\ log \in [Server -> Seq(LogEntry)] /\ currentTerm \in [Server -> Nat]
    BY MessageFieldsTypeOK
    DEF AppendRequests, MsgTypeOK, LogVarsTypeOK, ServerVarsTypeOK
<1>new. CASE request \notin messages
    <2>send. /\ request.msource \in Server /\ request.mdest \in Server
              /\ AppendEntries(request.msource, request.mdest)
              /\ request = AppendEntriesMessage(request.msource, request.mdest)
        BY <1>new, NextNewAppendRequestShape, MessageFieldsTypeOK DEF AppendRequests, MsgTypeOK
    <2> USE <2>send
    <2>keyOld. entry \in HistoricalEntryKeys
        BY AppendEntriesHistoricalEntryEdgesShape
        DEF HistoricalEntryKeys
    <2> PICK edge \in HistoricalEntryEdges:
            entry = [index |-> edge.index, term |-> edge.term]
        BY <2>keyOld DEF HistoricalEntryKeys
    <2>term. edge.term = currentTerm[request.msource]
        BY DEF AppendEntriesMessage
    <2> PICK owner \in Server: TermOwner(owner, edge.term, edge.index)
        BY HistoricalEntryEdgeHasTermOwner 
    <2>leaderWon. Won(request.msource, currentTerm[request.msource])
        BY DEF ActiveLeaderWonInv, AppendEntries
    <2>ownerWon. Won(owner, currentTerm[request.msource]) BY <2>term DEF TermOwner
    <2>termType. currentTerm[request.msource] \in Nat BY <1>types
    <2>ownerSame. owner = request.msource
        BY <2>termType, <2>ownerWon, <2>leaderWon
        DEF WonUniqueInv
    <2>owner.
        /\ edge.index \in DOMAIN log[request.msource]
        /\ log[request.msource][edge.index].term = currentTerm[request.msource]
        BY <2>ownerSame, <2>term
        DEF ServerVarsTypeOK, AppendEntries, TermOwner, OwnerActive, LogHasTermAt
    <2>snapshot.
        LET r == AppendEntriesMessage(request.msource, request.mdest) IN
        /\ r.mprevLogIndex > 0 => log[request.msource][r.mprevLogIndex].term = r.mprevLogTerm
        /\ \A offset \in DOMAIN r.mentries:
               r.mentries[offset] = log[request.msource][r.mprevLogIndex + offset]
        BY AppendEntriesSenderSnapshot 
    <2>empty. CASE request.mentries = << >>
        BY <2>empty, <2>owner, <2>snapshot, <1>types, LenProperties, SMT
        DEF AppendEntriesMessage
    <2>nonempty. CASE request.mentries # << >>
        <3>nextType. nextIndex[request.msource][request.mdest] \in Nat
            BY DEF LeaderVarsTypeOK
        <3>start. /\ nextIndex[request.msource][request.mdest] >= 1
                   /\ nextIndex[request.msource][request.mdest] <= Len(log[request.msource]) + 1
            BY DEF LeaderVarsTypeOK, MatchIndexBelowNextIndex, NextIndexBound, AppendEntries
        <3>lengthType. Len(log[request.msource]) \in Nat BY <1>types, LenProperties
        <3>endpoint.
            AppendEntriesLastEntry(request.msource, request.mdest) \in Nat
            /\ AppendEntriesLastEntry(request.msource, request.mdest) <= nextIndex[request.msource][request.mdest]
            /\ AppendEntriesLastEntry(request.msource, request.mdest) <= Len(log[request.msource])
            BY ONLY <3>nextType, <3>lengthType, SMT DEF AppendEntriesLastEntry, Min
        <3>length.
            Len(request.mentries) =
                IF nextIndex[request.msource][request.mdest] <= AppendEntriesLastEntry(request.msource, request.mdest)
                THEN AppendEntriesLastEntry(request.msource, request.mdest) - nextIndex[request.msource][request.mdest] + 1
                ELSE 0
            BY <1>types, <3>start, <3>nextType, <3>endpoint, SubSeqProperties
            DEF AppendEntriesMessage, AppendEntriesEntries
        <3>nonzero. Len(request.mentries) > 0
            BY <1>types, <2>nonempty, EmptySeq, LenProperties, SMT
        <3>single. Len(request.mentries) = 1
            BY <3>length, <3>endpoint, <3>nextType, <3>nonzero, SMT
        <3>first. 1 \in DOMAIN request.mentries BY <1>types, <3>single, LenProperties
        <3>index. edge.index = request.mprevLogIndex + 1 BY <3>single
        <3>payload. request.mentries[1] = log[request.msource][edge.index]
            BY <3>first, <3>index, <2>snapshot
        <3>term. entry.term = currentTerm[request.msource]
            BY <2>term
        <3> QED BY <3>payload, <2>owner, <3>term, <2>nonempty
    <2> QED BY <2>empty, <2>nonempty
<1>old. CASE request \in messages
    <2>oldKey. CASE entry \in HistoricalEntryKeys
        BY <2>oldKey, <1>old DEF RequestAcknowledgmentAnchorInv, AppendRequests
    <2>fresh. CASE entry \notin HistoricalEntryKeys
        <3>client. \E leader \in Server, value \in Value: ClientRequest(leader, value)
            BY <2>fresh, AppendEntriesHistoricalEntryEdgesShape, HandleAppendEntriesRequestHistoricalEntryEdgesShape, NextOtherHistoricalEntryEdgesShape
            DEF HistoricalEntryKeys
        <3> PICK leader \in Server, value \in Value: ClientRequest(leader, value) BY <3>client
        <3> DEFINE edge == LogEntryEdge(log'[leader], Len(log[leader]) + 1)
        <3>key. entry = [index |-> edge.index, term |-> edge.term]
            BY <2>fresh, ClientRequestHistoricalEntryEdgesShape
            DEF HistoricalEntryKeys, edge
        <3>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
            BY <1>types DEF LogEntry
        <3>freshKey. /\ edge.index = Len(log[leader]) + 1 /\ edge.term = currentTerm[leader]
            BY <1>types, <3>newEntry, AppendProperties
            DEF edge, ClientRequest, LogEntryEdge
        <3>won. Won(leader, currentTerm[leader]) BY DEF ActiveLeaderWonInv, ClientRequest
        <3>preRequest. request \in AppendRequests BY <1>old DEF AppendRequests
        <3>requestWon. Won(request.msource, request.mterm)
            BY <3>preRequest DEF AppendRequestSenderWonInv
        <3>term. request.mterm = currentTerm[leader] BY <3>key, <3>freshKey
        <3>sender. request.msource = leader
            BY <1>types, <3>term, <3>requestWon, <3>won
            DEF WonUniqueInv
        <3>bound. request.mprevLogIndex + Len(request.mentries) <= Len(log[leader])
            BY <3>preRequest, <3>sender, <3>term
            DEF AppendRequests, RequestIndexBound, ClientRequest
        <3>length. Len(log[leader]) \in Nat BY <1>types, LenProperties
        <3> QED BY <3>bound, <3>key, <3>freshKey, <3>length, SMT
    <2> QED BY <2>oldKey, <2>fresh
<1> QED BY <1>new, <1>old

LEMMA CandidateEntryEvidenceRetainedInit == Init => CandidateEntryEvidenceRetainedInv
    BY Isa DEF Init, InitLogVars, CandidateEntryEvidenceRetainedInv,
        ClusterAgreeCandidateEntries, HistoricalEntryKeys, HistoricalEntryEdges, AppendRequests

LEMMA CandidateEntryEvidenceRetainedNext ==
    /\ LogVarsTypeOK /\ LogVarsTypeOK'
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LeaderVarsTypeOK
    /\ ResponseIndexBound
    /\ RequestCommitIndexBound
    /\ LogTermBoundInv
    /\ AppendRequestRootTerm
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ WonUniqueInv /\ WonUniqueInv'
    /\ CandidateEntryEvidenceRetainedInv
    /\ RequestAcknowledgmentAnchorInv
    /\ ActiveLeaderWonInv
    /\ SuccessfulResponseRecipientWonInv
    /\ StableCandidateReplicaPrefixes
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => CandidateEntryEvidenceRetainedInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ServerVarsTypeOK',
                    WonUniqueInv',
                    LeaderVarsTypeOK,
                    AppendRequestRootTerm,
                    LogTermBoundInv,
                    LogVarsTypeOK',
                    CandidateEntryEvidenceRetainedInv,
                    StableCandidateReplicaPrefixes,
                    RequestCommitIndexBound,
                    RequestAcknowledgmentAnchorInv,
                    ActiveLeaderWonInv,
                    WonUniqueInv,
                    SuccessfulResponseRecipientWonInv,
                    ResponseIndexBound,
                    CurrentTermMonotonic,
                    [Next]_vars,
                    NEW entry \in ClusterAgreeCandidateEntries',
                    NEW server \in Server,
                    EntryAgreementEvidence(server, entry.index, entry.term)'
             PROVE LogHasTermAt(server, entry.term, entry.index)'
    BY DEF CandidateEntryEvidenceRetainedInv
<1>oldKey. CASE entry \in HistoricalEntryKeys
    <2>eligible. entry \in ClusterAgreeCandidateEntries
        BY <1>oldKey, ExistingHistoricalKeysCannotBecomeEligible
    <2>types. /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
               /\ log \in [Server -> Seq(LogEntry)]
               /\ log' \in [Server -> Seq(LogEntry)]
        BY <1>oldKey, HistoricalEntryKeyHasWinner
        DEF LogVarsTypeOK
    <2>retain. EntryAgreementEvidence(server, entry.index, entry.term) =>
            LogHasTermAt(server, entry.term, entry.index)'
        <3> SUFFICES ASSUME EntryAgreementEvidence(server, entry.index, entry.term)
                     PROVE LogHasTermAt(server, entry.term, entry.index)'
            OBVIOUS
        <3>replica. server \in ClusterReplicated(entry.index, entry.term)
            BY <2>eligible
            DEF CandidateEntryEvidenceRetainedInv, LogHasTermAt, ClusterReplicated
        <3>prefix. /\ entry.index \in DOMAIN log'[server]
                    /\ SubSeq(log'[server], 1, entry.index)
                          = SubSeq(log[server], 1, entry.index)
            BY <2>eligible, <3>replica DEF StableCandidateReplicaPrefixes
        <3>bounds. /\ entry.index <= Len(log[server])
                    /\ entry.index <= Len(log'[server])
                    /\ entry.index \in 1..entry.index
            BY <2>types, <3>replica, <3>prefix, LenProperties, SMT
            DEF ClusterReplicated
        <3>same. log'[server][entry.index] = log[server][entry.index]
            BY <2>types, <3>prefix, <3>bounds, EqualSequencePrefixesEntryEqual
        <3> QED BY <3>replica, <3>prefix, <3>same DEF LogHasTermAt, ClusterReplicated
    <2>oldEvidence. CASE EntryAgreementEvidence(server, entry.index, entry.term)
        BY <2>oldEvidence, <2>retain
    <2>winner. CASE Won(server, entry.term)'
        <3> PICK owner \in Server: TermOwner(owner, entry.term, entry.index)
            BY <1>oldKey, HistoricalEntryKeyHasWinner 
        <3>won. Won(owner, entry.term)'
            BY NextWonMonotonicShape DEF TermOwner
        <3>same. owner = server
            BY <2>types, <2>winner, <3>won
            DEF WonUniqueInv
        <3>evidence. EntryAgreementEvidence(server, entry.index, entry.term)
            BY <3>same DEF TermOwner, EntryAgreementEvidence
        <3> QED BY <2>retain, <3>evidence
    <2>newAck. CASE /\ ~EntryAgreementEvidence(server, entry.index, entry.term)
                      /\ ~Won(server, entry.term)'
        <3> PICK response \in messages' \ messages:
                /\ response.mtype = AppendEntriesResponse /\ response.msuccess
                /\ response.msource = server /\ response.mterm = entry.term
                /\ response.mmatchIndex = entry.index
            BY <2>newAck DEF EntryAgreementEvidence
        <3> PICK request \in AppendRequests:
                /\ HandleAppendEntriesRequest(request.mdest, request.msource, request)
                /\ response.mdest = request.msource /\ response.mterm = request.mterm
            BY NextNewSuccessfulAppendResponseShape
        <3>types. /\ request.mdest \in Server /\ request.msource \in Server
                   /\ request.mprevLogIndex \in Nat /\ request.mentries \in Seq(LogEntry)
                   /\ Len(request.mentries) \in Nat /\ Len(request.mentries) <= 1
                   /\ log \in [Server -> Seq(LogEntry)]
                   /\ currentTerm \in [Server -> Nat]
                   /\ Len(log[request.mdest]) \in Nat
            BY MessageFieldsTypeOK, LenProperties
            DEF AppendRequests, MsgTypeOK, LogVarsTypeOK, ServerVarsTypeOK, RequestCommitIndexBound
        <3>sent. response = [mtype |-> AppendEntriesResponse,
                             mterm |-> currentTerm[request.mdest],
                             msuccess |-> TRUE,
                             mmatchIndex |-> request.mprevLogIndex + Len(request.mentries),
                             msource |-> request.mdest, mdest |-> request.msource]
            BY <3>types
            DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages
        <3>accepted. /\ request.mterm = currentTerm[request.mdest]
                      /\ state[request.mdest] # Leader
                      /\ request.mprevLogIndex \in 0..Len(log[request.mdest])
                      /\ (request.mprevLogIndex > 0 =>
                            log[request.mdest][request.mprevLogIndex].term = request.mprevLogTerm)
            BY <3>types, SMT
            DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages
        <3>endpoint. /\ server = request.mdest
                      /\ entry.term = request.mterm
                      /\ entry.index = request.mprevLogIndex + Len(request.mentries)
            BY <3>sent
        <3>requestTerm. IF request.mentries = << >>
                   THEN request.mprevLogTerm = entry.term
                   ELSE request.mentries[1].term = entry.term
            BY <1>oldKey, <3>endpoint DEF RequestAcknowledgmentAnchorInv
        <3>empty. CASE request.mentries = << >>
            <4>index. entry.index = request.mprevLogIndex
                BY <3>types, <3>endpoint, <3>empty, EmptySeq, SMT
            <4>positive. request.mprevLogIndex > 0
                BY <2>types, <3>types, <4>index, SMT
            <4>range. entry.index \in 1..Len(log[request.mdest])
                BY <3>types, <3>accepted, <4>index, <4>positive, SMT
            <4>previous. log[request.mdest][request.mprevLogIndex].term = request.mprevLogTerm
                BY <3>accepted, <4>positive
            <4>term. log[request.mdest][entry.index].term = entry.term
                BY <3>requestTerm, <3>empty, <4>index, <4>previous
            <4>unchanged. log' = log BY <3>empty DEF HandleAppendEntriesRequest
            <4> QED BY <3>types, <3>endpoint, <4>range, <4>term, <4>unchanged, LenProperties
                DEF LogHasTermAt
        <3>nonempty. CASE request.mentries # << >>
            <4>payload. /\ Len(request.mentries) = 1
                          /\ 1 \in DOMAIN request.mentries
                          /\ request.mentries[1] \in LogEntry
                          /\ entry.index = request.mprevLogIndex + 1
                          /\ request.mentries[1].term = entry.term
                BY <3>types, <3>endpoint, <3>requestTerm, <3>nonempty,
                    EmptySeq, LenProperties, ElementOfSeq, SMT
            <4>replace. CASE \/ Len(log[request.mdest]) = request.mprevLogIndex
                                \/ log[request.mdest][request.mprevLogIndex + 1].term
                                      # request.mentries[1].term
                <5>shape. log'[request.mdest] =
                        Append(SubSeq(log[request.mdest], 1, request.mprevLogIndex),
                               request.mentries[1])
                    BY <3>types, <3>accepted, <3>nonempty, <4>replace
                    DEF HandleAppendEntriesRequest
                <5>cut. /\ request.mprevLogIndex \in Nat
                         /\ request.mprevLogIndex <= Len(log[request.mdest])
                    BY <3>types, <3>accepted, SMT
                <5>prefixType. SubSeq(log[request.mdest], 1, request.mprevLogIndex) \in Seq(LogEntry)
                    BY <3>types, <5>cut, SubSeqTypeOK
                <5>prefixLength. Len(SubSeq(log[request.mdest], 1, request.mprevLogIndex))
                        = request.mprevLogIndex
                    BY <3>types, <5>cut, SubSeqProperties, 1 \in Int, Nat \subseteq Int
                <5>length. Len(log'[request.mdest]) = request.mprevLogIndex + 1
                    BY <4>payload, <5>shape, <5>prefixType, <5>prefixLength, AppendProperties
                <5>postType. log'[request.mdest] \in Seq(LogEntry)
                    BY <4>payload, <5>shape, <5>prefixType, AppendProperties
                <5>domain. entry.index \in DOMAIN log'[request.mdest]
                    BY <3>types, <4>payload, <5>length, <5>postType, LenProperties, SMT
                <5>copy. log'[request.mdest][entry.index] = request.mentries[1]
                    BY <4>payload, <5>shape, <5>prefixType, <5>prefixLength, AppendProperties
                <5> QED BY <3>endpoint, <4>payload, <5>domain, <5>copy DEF LogHasTermAt
            <4>matched. CASE ~(\/ Len(log[request.mdest]) = request.mprevLogIndex
                                  \/ log[request.mdest][request.mprevLogIndex + 1].term
                                        # request.mentries[1].term)
                <5>strict. request.mprevLogIndex < Len(log[request.mdest])
                    BY <3>types, <3>accepted, <4>matched, SMT
                <5>range. entry.index \in 1..Len(log[request.mdest])
                    BY <3>types, <4>payload, <5>strict, SMT
                <5>same. log[request.mdest][request.mprevLogIndex + 1].term
                        = request.mentries[1].term
                    BY <4>matched
                <5>term. log[request.mdest][entry.index].term = entry.term
                    BY <4>payload, <5>same
                <5>unchanged. log' = log
                    BY <3>accepted, <3>nonempty, <4>matched DEF HandleAppendEntriesRequest
                <5> QED BY <3>types, <3>endpoint, <5>range, <5>term, <5>unchanged, LenProperties
                    DEF LogHasTermAt
            <4> QED BY <4>replace, <4>matched
        <3> QED BY <3>empty, <3>nonempty
    <2> QED BY <2>oldEvidence, <2>winner, <2>newAck
<1>fresh. CASE entry \notin HistoricalEntryKeys
    <2> PICK leader \in Server, value \in Value:
            /\ ClientRequest(leader, value)
            /\ entry.index = Len(log[leader]) + 1
            /\ entry.term = currentTerm[leader]
            /\ entry = [index |-> Len(log[leader]) + 1,
                         term |-> currentTerm[leader]]
        BY <1>fresh, FreshCandidateEntryOriginNext
    <2>types. /\ currentTerm[leader] \in Nat
               /\ log[leader] \in Seq(LogEntry)
               /\ Len(log[leader]) \in Nat
               /\ log \in [Server -> Seq(LogEntry)]
        BY LenProperties
        DEF ServerVarsTypeOK, LogVarsTypeOK
    <2>client. /\ state[leader] = Leader /\ messages' = messages
                /\ entry.index = Len(log[leader]) + 1
                /\ entry.term = currentTerm[leader]
        BY DEF ClientRequest
    <2>votes. \A candidate \in Server: Won(candidate, entry.term)' = Won(candidate, entry.term)
        BY <2>client DEF Won, Started, VoteFor, Grant
    <2>leaderWon. Won(leader, entry.term)
        BY <2>client DEF ActiveLeaderWonInv
    <2>winner. CASE Won(server, entry.term)'
        <3>won. Won(server, entry.term) BY <2>votes, <2>winner
        <3>same. server = leader
            BY <2>types, <2>client, <2>leaderWon, <3>won
            DEF WonUniqueInv
        <3>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
            BY <2>types DEF LogEntry
        <3>clientLog. log'[leader] =
                Append(log[leader], [term |-> currentTerm[leader], value |-> value])
            BY <2>types DEF ClientRequest
        <3>entry. /\ entry.index \in DOMAIN log'[leader]
                   /\ log'[leader][entry.index] =
                         [term |-> currentTerm[leader], value |-> value]
            BY <2>types, <2>client, <3>newEntry, <3>clientLog,
                AppendProperties, LenProperties, Isa
        <3> QED BY <2>client, <3>same, <3>entry DEF LogHasTermAt
    <2>ack. CASE ~Won(server, entry.term)'
        <3> PICK response \in messages:
                /\ response.mtype = AppendEntriesResponse /\ response.msuccess
                /\ response.msource = server /\ response.mterm = entry.term
                /\ response.mmatchIndex = entry.index
            BY <2>client, <2>ack DEF EntryAgreementEvidence
        <3>recipientType. response.mdest \in Server
            BY MessageFieldsTypeOK
            DEF MsgTypeOK
        <3>recipientWon. Won(response.mdest, entry.term)
            BY DEF SuccessfulResponseRecipientWonInv
        <3>recipient. response.mdest = leader
            BY <2>types, <2>client, <2>leaderWon, <3>recipientType,
                <3>recipientWon
            DEF WonUniqueInv
        <3>bound. entry.index <= Len(log[leader])
            BY <2>client, <3>recipient
            DEF ResponseIndexBound
        <3> QED BY <2>types, <2>client, <3>bound, SMT
    <2> QED BY <2>winner, <2>ack
<1> QED BY <1>oldKey, <1>fresh

LEMMA CandidateAppendPrefixInit == Init => CandidateAppendPrefixInv
    BY Isa DEF Init, InitLogVars, CandidateAppendPrefixInv,
        ClusterAgreeCandidateEntries, HistoricalEntryKeys, HistoricalEntryEdges, AppendRequests

LEMMA CandidateAppendPrefixNext ==
    /\ LogVarsTypeOK /\ LogVarsTypeOK'
    /\ MsgTypeOK /\ MsgTypeOK'
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LeaderVarsTypeOK
    /\ RequestIndexBound
    /\ ResponseIndexBound
    /\ LogTermBoundInv
    /\ GrantTermBoundInv
    /\ AppendRequestRootTerm
    /\ SendInvariant
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ WonUniqueInv /\ WonUniqueInv'
    /\ SuccessfulResponseRecipientWonInv
    /\ ActiveLeaderWonInv
    /\ LogMatchingInv /\ LogMatchingInv'
    /\ LeaderCandidateEntryInv
    /\ CandidateEntryEvidenceRetainedInv
    /\ CandidateAppendPrefixInv
    /\ ActiveAppendRequestSnapshotInv
    /\ AppendRequestSenderWonInv
    /\ StableCandidateReplicaPrefixes
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => CandidateAppendPrefixInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ServerVarsTypeOK',
                    WonUniqueInv',
                    LeaderVarsTypeOK,
                    AppendRequestRootTerm,
                    LogTermBoundInv,
                    ResponseIndexBound,
                    GrantTermBoundInv,
                    SuccessfulResponseRecipientWonInv,
                    WonUniqueInv,
                    ActiveLeaderWonInv,
                    LogVarsTypeOK',
                    MsgTypeOK',
                    LogMatchingInv,
                    LogMatchingInv',
                    LeaderCandidateEntryInv,
                    CandidateEntryEvidenceRetainedInv,
                    CandidateAppendPrefixInv,
                    StableCandidateReplicaPrefixes,
                    ActiveAppendRequestSnapshotInv,
                    RequestIndexBound,
                    SendInvariant,
                    AppendRequestSenderWonInv,
                    CurrentTermMonotonic,
                    [Next]_vars,
                    NEW request \in AppendRequests',
                    NEW entry \in ClusterAgreeCandidateEntries',
                    entry.term <= request.mterm,
                    NEW server \in ClusterReplicated(entry.index, entry.term)',
                    request.mprevLogIndex < entry.index,
                    request.mentries # << >>
             PROVE request.mentries[1].term =
                    log'[server][request.mprevLogIndex + 1].term
    BY DEF CandidateAppendPrefixInv, AppendRequestPrefixCompatible
<1>types. /\ request.msource \in Server /\ request.mterm \in Nat
           /\ request.mprevLogIndex \in Nat
           /\ request.mentries \in Seq(LogEntry)
           /\ server \in Server /\ log' \in [Server -> Seq(LogEntry)]
    BY MessageFieldsTypeOK
    DEF AppendRequests, ClusterReplicated, MsgTypeOK, LogVarsTypeOK
<1>newRequest. CASE request \notin messages
    <2>send. /\ request.msource \in Server /\ request.mdest \in Server
              /\ AppendEntries(request.msource, request.mdest)
              /\ request = AppendEntriesMessage(request.msource, request.mdest)
        BY <1>newRequest, NextNewAppendRequestShape, MessageFieldsTypeOK DEF AppendRequests, MsgTypeOK
    <2> USE <2>send
    <2>oldKey. entry \in HistoricalEntryKeys
        BY AppendEntriesHistoricalEntryEdgesShape
        DEF ClusterAgreeCandidateEntries, HistoricalEntryKeys
    <2>eligible. entry \in ClusterAgreeCandidateEntries
        BY <2>oldKey, ExistingHistoricalKeysCannotBecomeEligible
    <2>entryType. /\ entry.index \in Nat /\ entry.term \in Nat
        BY <2>oldKey, HistoricalEntryKeyHasWinner
    <2>preTypes. /\ log[request.msource] \in Seq(LogEntry)
                  /\ log[server] \in Seq(LogEntry)
        BY <1>types DEF LogVarsTypeOK
    <2>unchanged. log' = log BY DEF AppendEntries
    <2>serverEntry. /\ entry.index \in DOMAIN log[server]
                     /\ log[server][entry.index].term = entry.term
        BY <2>unchanged DEF ClusterReplicated
    <2>term. entry.term <= currentTerm[request.msource]
        BY DEF AppendEntriesMessage
    <2>leaderEntry. LogHasTermAt(request.msource, entry.term, entry.index)
        BY <2>eligible, <2>term
        DEF LeaderCandidateEntryInv, AppendEntries
    <2>leaderDomain. entry.index \in DOMAIN log[request.msource]
        BY <2>leaderEntry DEF LogHasTermAt
    <2>serverDomain. entry.index \in DOMAIN log[server]
        BY <2>serverEntry
    <2>endpoints.
        entry.index \in (1..Len(log[request.msource])) \cap (1..Len(log[server]))
        BY <2>entryType, <2>preTypes, <2>leaderDomain, <2>serverDomain,
            LenProperties
    <2>sameAtEnd. log[request.msource][entry.index].term =
            log[server][entry.index].term
        BY <2>leaderEntry, <2>serverEntry DEF LogHasTermAt
    <2>shared. SubSeq(log[request.msource], 1, entry.index) =
            SubSeq(log[server], 1, entry.index)
        BY <1>types, <2>endpoints, <2>sameAtEnd
        DEF LogMatchingInv
    <2>point. /\ request.mprevLogIndex + 1 \in Nat
                /\ request.mprevLogIndex + 1 \in 1..entry.index
        BY <1>types, <2>entryType, SMT
    <2>points. /\ request.mprevLogIndex + 1 \in DOMAIN log[request.msource]
                 /\ request.mprevLogIndex + 1 \in DOMAIN log[server]
        BY <2>preTypes, <2>endpoints, <2>point, LenProperties
    <2>first. 1 \in DOMAIN request.mentries
        BY <1>types, EmptySeq, LenProperties, SMT
    <2>payload. request.mentries[1] =
            log[request.msource][request.mprevLogIndex + 1]
        BY <2>first, AppendEntriesSenderSnapshot
    <2>matched. log[request.msource][request.mprevLogIndex + 1] =
            log[server][request.mprevLogIndex + 1]
        BY <2>entryType, <2>preTypes, <2>endpoints, <2>point, <2>shared,
            EqualSequencePrefixesEntryEqual
    <2> QED BY <2>unchanged, <2>payload, <2>matched
<1>fresh. CASE request \in messages /\ entry \notin HistoricalEntryKeys
    <2>client. \E leader \in Server, value \in Value:
                   /\ ClientRequest(leader, value)
                   /\ entry.index = Len(log[leader]) + 1
                   /\ entry.term = currentTerm[leader]
                   /\ entry = [index |-> Len(log[leader]) + 1,
                                term |-> currentTerm[leader]]
        BY <1>fresh, FreshCandidateEntryOriginNext
    <2> PICK leader \in Server, value \in Value:
            /\ ClientRequest(leader, value)
            /\ entry.index = Len(log[leader]) + 1
            /\ entry.term = currentTerm[leader]
            /\ entry = [index |-> Len(log[leader]) + 1,
                         term |-> currentTerm[leader]]
        BY <2>client
    <2>newEntry. [term |-> currentTerm[leader], value |-> value] \in LogEntry
        BY DEF ServerVarsTypeOK, LogEntry
    <2>stateTypes. /\ currentTerm[leader] \in Nat
                    /\ log[leader] \in Seq(LogEntry)
                    /\ Len(log[leader]) \in Nat
        BY LenProperties
        DEF ServerVarsTypeOK, LogVarsTypeOK
    <2>clientLog. log'[leader] = Append(log[leader],
            [term |-> currentTerm[leader], value |-> value])
        BY <2>client, <2>stateTypes
        DEF LogVarsTypeOK, ClientRequest
    <2>shape. /\ entry.index = Len(log[leader]) + 1
               /\ entry.term = currentTerm[leader]
        BY <2>client
    <2>quorum. Blocking(ClusterMightAgree(Len(log[leader]) + 1,
                           currentTerm[leader]))
        BY <2>shape, <2>client, Isa
        DEF ClusterAgreeCandidateEntries, Blocking, ClientRequest, ClusterMightAgree, EntryAgreementEvidence, Won, Started, VoteFor, Grant
    <2>requestBound. request.mterm <= currentTerm[leader]
        BY <1>fresh, <2>client, <2>quorum,
            FreshClientKeyHasNoLaterHistoricalRequest
        DEF AppendRequests
    <2>sameTerm. request.mterm = currentTerm[leader]
        BY <1>types, <2>stateTypes, <2>shape, <2>requestBound, SMT
    <2>requestWon. Won(request.msource, request.mterm)
        BY <1>fresh DEF AppendRequestSenderWonInv, AppendRequests
    <2>leaderWon. Won(leader, currentTerm[leader])
        BY DEF ActiveLeaderWonInv, ClientRequest
    <2>source. request.msource = leader
        BY <1>types, <2>sameTerm, <2>requestWon, <2>leaderWon
        DEF WonUniqueInv
    <2>snapshot.
        \A offset \in DOMAIN request.mentries:
            request.mentries[offset] =
                log[leader][request.mprevLogIndex + offset]
        BY <2>source, <2>sameTerm
        DEF ActiveAppendRequestSnapshotInv, ClientRequest, AppendRequests
    <2>oldRequest. request \in AppendRequests
        BY <1>fresh DEF ClientRequest, AppendRequests
    <2>sameServer. server = leader
        <3>other. CASE server # leader
            <4>oldLog. log'[server] = log[server]
                BY <1>types, <2>client, <3>other DEF ClientRequest
            <4>oldKey. entry \in HistoricalEntryKeys
                BY <2>client, <2>shape, <4>oldLog
                DEF ClusterReplicated, HistoricalEntryKeys, HistoricalEntryEdges, LogEntryEdge
            <4> QED BY <1>fresh, <4>oldKey
        <3>same. CASE server = leader BY <3>same
        <3> QED BY <3>other, <3>same
    <2>first. 1 \in DOMAIN request.mentries
        BY <1>types, EmptySeq, LenProperties, SMT
    <2>nonempty. Len(request.mentries) > 0
        BY <1>types, EmptySeq, LenProperties, SMT
    <2>requestIndex.
        request.mprevLogIndex + Len(request.mentries) <= Len(log[request.msource])
        BY <1>types, <2>oldRequest, <2>source, <2>sameTerm,
            <2>client
        DEF RequestIndexBound, AppendRequests, ClientRequest
    <2>lengthType. Len(request.mentries) \in Nat
        BY <1>types, LenProperties
    <2>requestIndexLeader.
        request.mprevLogIndex + Len(request.mentries) <= Len(log[leader])
        BY <2>requestIndex, <2>source
    <2>one. 1 <= Len(request.mentries)
        BY <2>nonempty, <2>lengthType, SMT
    <2>payloadBound.
        request.mprevLogIndex + 1 <=
            request.mprevLogIndex + Len(request.mentries)
        BY <1>types, <2>one, <2>lengthType, SMT
    <2>bound. request.mprevLogIndex + 1 <= Len(log[leader])
        BY <1>types, <2>lengthType, <2>stateTypes,
            <2>payloadBound, <2>requestIndexLeader, NatLeqTransitive
    <2>domain. request.mprevLogIndex + 1 \in DOMAIN log[leader]
        BY <1>types, <2>stateTypes, <2>bound, LenProperties
    <2>postLog. log'[leader] = Append(log[leader],
            [term |-> currentTerm[leader], value |-> value])
        BY <2>clientLog
    <2>retained. log'[leader][request.mprevLogIndex + 1] =
            log[leader][request.mprevLogIndex + 1]
        BY <2>stateTypes, <2>domain, <2>newEntry, <2>postLog,
            AppendProperties
    <2> QED BY <2>snapshot, <2>sameServer, <2>first, <2>retained
<1>old. CASE request \in messages /\ entry \in HistoricalEntryKeys
    <2>eligible. entry \in ClusterAgreeCandidateEntries
        BY <1>old, ExistingHistoricalKeysCannotBecomeEligible
    <2>oldRequest. request \in AppendRequests
        BY <1>old DEF AppendRequests
    <2> PICK owner \in Server: TermOwner(owner, entry.term, entry.index)
        BY <1>old, HistoricalEntryKeyHasWinner 
    <2>ownerEntry. LogHasTermAt(owner, entry.term, entry.index)
        BY <2>eligible
        DEF CandidateEntryEvidenceRetainedInv, EntryAgreementEvidence, TermOwner
    <2>ownerReplica. owner \in ClusterReplicated(entry.index, entry.term)
        BY <2>ownerEntry DEF ClusterReplicated, LogHasTermAt
    <2>preTypes. /\ log \in [Server -> Seq(LogEntry)]
                   /\ entry.index \in Nat \ {0} /\ entry.term \in Nat
        BY <1>old, HistoricalEntryKeyHasWinner
        DEF LogVarsTypeOK
    <2>point. /\ request.mprevLogIndex + 1 \in Nat
                /\ request.mprevLogIndex + 1 \in 1..entry.index
        BY <1>types, <2>preTypes, SMT
    <2>ownerBounds. /\ entry.index \in 1..Len(log[owner])
                      /\ request.mprevLogIndex + 1 \in DOMAIN log[owner]
        BY <2>preTypes, <2>ownerEntry, <2>point, LenProperties
        DEF LogHasTermAt
    <2>payload. request.mentries[1].term =
            log[owner][request.mprevLogIndex + 1].term
        BY <2>oldRequest, <2>eligible, <2>ownerReplica
        DEF CandidateAppendPrefixInv
    <2>retained. /\ owner \in ClusterReplicated(entry.index, entry.term)'
                   /\ log'[owner][request.mprevLogIndex + 1] =
                          log[owner][request.mprevLogIndex + 1]
        <3>prefix. /\ entry.index \in DOMAIN log'[owner]
                    /\ SubSeq(log'[owner], 1, entry.index) =
                           SubSeq(log[owner], 1, entry.index)
            BY <2>eligible, <2>ownerReplica DEF StableCandidateReplicaPrefixes
        <3>bounds. entry.index \in 1..Len(log'[owner])
            BY <1>types, <2>preTypes, <3>prefix, LenProperties
        <3>entries. /\ log'[owner][entry.index] = log[owner][entry.index]
                     /\ log'[owner][request.mprevLogIndex + 1] =
                            log[owner][request.mprevLogIndex + 1]
            BY <1>types, <2>preTypes, <2>point, <2>ownerBounds,
                <3>bounds, <3>prefix, EqualSequencePrefixesEntryEqual
        <3> QED BY <2>ownerReplica, <3>prefix, <3>entries DEF ClusterReplicated
    <2>endpoints. entry.index \in
            (1..Len(log'[owner])) \cap (1..Len(log'[server]))
        BY <1>types, <2>retained, LenProperties DEF ClusterReplicated
    <2>shared. SubSeq(log'[owner], 1, entry.index) =
            SubSeq(log'[server], 1, entry.index)
        BY <2>retained, <2>endpoints DEF LogMatchingInv, ClusterReplicated
    <2>matched. log'[owner][request.mprevLogIndex + 1] =
            log'[server][request.mprevLogIndex + 1]
        BY <1>types, <2>preTypes, <2>point, <2>endpoints, <2>shared,
            EqualSequencePrefixesEntryEqual
    <2> QED BY <2>payload, <2>retained, <2>matched
<1> QED BY <1>newRequest, <1>fresh, <1>old

LEMMA HistoricalVoteProtectionInit == Init => HistoricalVoteProtectionInv
    BY Isa DEF Init, InitLogVars, HistoricalVoteProtectionInv,
        ClusterAgreeCandidateEntries, HistoricalEntryKeys, HistoricalEntryEdges, AppendRequests

LEMMA HistoricalVoteProtectionNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK /\ MsgTypeOK'
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LeaderVarsTypeOK
    /\ GrantTermBoundInv
    /\ AppendRequestRootTerm
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ LogTermsMonotonic
    /\ HistoricalVoteProtectionInv
    /\ PositiveVoteRequestOriginInv
    /\ WonUniqueInv'
    /\ VoteRequestsUniformInv'
    /\ CandidateEntryEvidenceRetainedInv'
    /\ CurrentTermMonotonic
    /\ MessagesMonotonic
    /\ [Next]_vars
    => HistoricalVoteProtectionInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ServerVarsTypeOK',
                    WonUniqueInv',
                    LeaderVarsTypeOK,
                    AppendRequestRootTerm,
                    GrantTermBoundInv,
                    MsgTypeOK',
                    VoteRequestsUniformInv',
                    LogTermsMonotonic,
                    CandidateEntryEvidenceRetainedInv',
                    HistoricalVoteProtectionInv,
                    PositiveVoteRequestOriginInv,
                    CurrentTermMonotonic, MessagesMonotonic,
                    [Next]_vars,
                    NEW request \in messages',
                    NEW entry \in ClusterAgreeCandidateEntries',
                    request.mtype = RequestVoteRequest,
                    entry.term < request.mterm,
                    Grant(request.mdest, request.msource, request.mterm)',
                    EntryAgreementEvidence(request.mdest, entry.index, entry.term)'
             PROVE VoteRequestCoversEntry(request, entry)
    BY DEF HistoricalVoteProtectionInv
<1>types. /\ request.msource \in Server /\ request.mdest \in Server
           /\ request.mterm \in Nat
    BY MessageFieldsTypeOK
    DEF MsgTypeOK
<1>currentType. currentTerm[request.mdest] \in Nat
    BY <1>types
    DEF ServerVarsTypeOK
<1>oldKey. CASE entry \in HistoricalEntryKeys
    <2>eligible. entry \in ClusterAgreeCandidateEntries
        BY <1>oldKey, ExistingHistoricalKeysCannotBecomeEligible
    <2>entryType. entry.term \in Nat
        BY <1>oldKey, HistoricalEntryKeyHasWinner
    <2>oldGrant. CASE Grant(request.mdest, request.msource, request.mterm)
        <3>bound. request.mterm <= currentTerm[request.mdest]
            BY <1>types, <2>oldGrant
            DEF GrantTermBoundInv
        <3>potential. request.mdest \in ClusterMightAgree(entry.index, entry.term)
            BY <1>types, <1>oldKey, ExistingKeyPotentialAgreementCannotGrow
            DEF ClusterMightAgree, EntryAgreementEvidence
        <3>lowOrEvidence.
            \/ currentTerm[request.mdest] <= entry.term
            \/ EntryAgreementEvidence(request.mdest, entry.index, entry.term)
            BY <3>potential DEF ClusterMightAgree
        <3>notLow. ~(currentTerm[request.mdest] <= entry.term)
            BY <1>types, <1>currentType, <2>entryType, <3>bound, SMT
        <3>evidence. EntryAgreementEvidence(request.mdest, entry.index, entry.term)
            BY <3>lowOrEvidence, <3>notLow
        <3> PICK anchor \in messages:
                /\ anchor.mtype = RequestVoteRequest
                /\ anchor.msource = request.msource
                /\ anchor.mdest = request.mdest
                /\ anchor.mterm = request.mterm
            BY <2>oldGrant
            DEF PositiveVoteRequestOriginInv, Grant
        <3>covered. VoteRequestCoversEntry(anchor, entry)
            BY <1>types, <2>entryType, <2>eligible, <2>oldGrant,
                <3>evidence, SMT
            DEF HistoricalVoteProtectionInv
        <3>same. /\ anchor.mlastLogTerm = request.mlastLogTerm
                  /\ anchor.mlastLogIndex = request.mlastLogIndex
            BY DEF MessagesMonotonic, VoteRequestsUniformInv
        <3> QED BY <3>covered, <3>same DEF VoteRequestCoversEntry
    <2>newGrant. CASE ~Grant(request.mdest, request.msource, request.mterm)
        <3> PICK response \in messages' \ messages:
                /\ response.mtype = RequestVoteResponse
                /\ response.mterm = request.mterm
                /\ response.mvoteGranted
                /\ response.msource = request.mdest
                /\ response.mdest = request.msource
            BY <2>newGrant DEF Grant
        <3> PICK inbound \in messages:
                /\ inbound.mtype = RequestVoteRequest
                /\ HandleRequestVoteRequest(inbound.mdest, inbound.msource, inbound)
                /\ response.msource = inbound.mdest
                /\ response.mdest = inbound.msource
                /\ response.mterm = inbound.mterm
                /\ LogUpToDate(inbound.mdest, inbound)
            BY NextNewPositiveVoteResponseShape
        <3>sameGrant. /\ inbound.msource = request.msource
                       /\ inbound.mdest = request.mdest
                       /\ inbound.mterm = request.mterm
            OBVIOUS
        <3>copy. LogHasTermAt(inbound.mdest, entry.term, entry.index)
            BY <1>types, <3>sameGrant
            DEF CandidateEntryEvidenceRetainedInv, HandleRequestVoteRequest, LogHasTermAt
        <3>last. /\ entry.term <= LastTerm(log[inbound.mdest])
                 /\ entry.index <= Len(log[inbound.mdest])
            BY <1>types, <1>oldKey, <3>sameGrant, <3>copy,
                HistoricalEntryKeysTypeOK, LenProperties
            DEF LogVarsTypeOK, LogHasTermAt, LastTerm, LogTermsMonotonic, OrderedLogTerms
        <3>fields. /\ inbound.mlastLogTerm \in Nat /\ inbound.mlastLogIndex \in Nat
                   /\ entry.index \in Nat /\ LastTerm(log[inbound.mdest]) \in Nat
                   /\ Len(log[inbound.mdest]) \in Nat
            BY <1>types, <1>oldKey, <3>sameGrant, MessageFieldsTypeOK, HistoricalEntryKeysTypeOK,
                LastTermTypeOK, LenProperties
            DEF MsgTypeOK, LogVarsTypeOK
        <3>covered. VoteRequestCoversEntry(inbound, entry)
            BY <3>last, <3>fields, <2>entryType, SMT
            DEF LogUpToDate, VoteRequestCoversEntry
        <3>same. /\ inbound.mlastLogTerm = request.mlastLogTerm
                  /\ inbound.mlastLogIndex = request.mlastLogIndex
            BY <3>sameGrant DEF MessagesMonotonic, VoteRequestsUniformInv
        <3> QED BY <3>covered, <3>same DEF VoteRequestCoversEntry
    <2> QED BY <2>oldGrant, <2>newGrant
<1>fresh. CASE entry \notin HistoricalEntryKeys
    <2>client. \E leader \in Server, value \in Value:
                   /\ ClientRequest(leader, value)
                   /\ entry.index = Len(log[leader]) + 1
                   /\ entry.term = currentTerm[leader]
                   /\ entry = [index |-> Len(log[leader]) + 1, term |-> currentTerm[leader]]
        BY <1>fresh, FreshCandidateEntryOriginNext
    <2> PICK leader \in Server, value \in Value:
            /\ ClientRequest(leader, value)
            /\ entry.index = Len(log[leader]) + 1
            /\ entry.term = currentTerm[leader]
            /\ entry = [index |-> Len(log[leader]) + 1, term |-> currentTerm[leader]]
        BY <2>client
    <2>copy. LogHasTermAt(request.mdest, entry.term, entry.index)'
        BY <1>types DEF CandidateEntryEvidenceRetainedInv
    <2>owner. request.mdest = leader
        <3> SUFFICES ASSUME request.mdest # leader PROVE FALSE
            BY SMT
        <3>before. LogHasTermAt(request.mdest, entry.term, entry.index)
            BY <1>types, <2>copy DEF LogVarsTypeOK, ClientRequest, LogHasTermAt
        <3>historical. entry \in HistoricalEntryKeys
            BY <1>types, <3>before, Isa
            DEF HistoricalEntryKeys, HistoricalEntryEdges, LogEntryEdge, LogHasTermAt
        <3> QED BY <3>historical, <1>fresh
    <2>grant. Grant(request.mdest, request.msource, request.mterm)
        BY DEF ClientRequest, Grant
    <2>bound. request.mterm <= currentTerm[request.mdest]
        BY <1>types, <2>grant DEF GrantTermBoundInv
    <2>term. entry.term = currentTerm[request.mdest]
        BY <2>owner
    <2> QED BY <1>types, <1>currentType, <2>term, <2>bound, SMT
<1> QED BY <1>oldKey, <1>fresh

LEMMA LeaderCandidateEntryInit == Init => LeaderCandidateEntryInv
    BY DEF Init, InitServerVars, LeaderCandidateEntryInv

LEMMA LeaderCandidateEntryNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ LeaderVarsTypeOK
    /\ ResponseIndexBound
    /\ GrantTermBoundInv
    /\ AppendRequestRootTerm
    /\ CandidateCurrentTermFree
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ ActiveVotesInv
    /\ WonUniqueInv /\ WonUniqueInv'
    /\ PositiveVoteRequestOriginInv
    /\ CandidateRequestSnapshotInv
    /\ CandidateEntryEvidenceRetainedInv
    /\ CandidateNewerLogPrefixesInv
    /\ HistoricalVoteProtectionInv
    /\ SameTermEntryIntervalsInv
    /\ SuccessfulResponseRecipientWonInv
    /\ ActiveLeaderWonInv
    /\ LeaderCandidateEntryInv
    /\ CurrentTermMonotonic
    /\ [Next]_vars
    => LeaderCandidateEntryInv'
<1> SUFFICES ASSUME LogVarsTypeOK,
                    MsgTypeOK,
                    LogElectionInv,
                    MessageElectionInv,
                    ServerVarsTypeOK,
                    ActiveVotesInv,
                    WonUniqueInv,
                    CandidateCurrentTermFree,
                    PositiveVoteRequestOriginInv,
                    CandidateRequestSnapshotInv,
                    GrantTermBoundInv,
                    CandidateEntryEvidenceRetainedInv,
                    CandidateNewerLogPrefixesInv,
                    HistoricalVoteProtectionInv,
                    SameTermEntryIntervalsInv,
                    ServerVarsTypeOK',
                    WonUniqueInv',
                    LeaderVarsTypeOK,
                    AppendRequestRootTerm,
                    ResponseIndexBound,
                    SuccessfulResponseRecipientWonInv,
                    ActiveLeaderWonInv,
                    LeaderCandidateEntryInv,
                    CurrentTermMonotonic,
                    [Next]_vars,
                    NEW leader \in Server,
                    state'[leader] = Leader,
                    NEW entry \in ClusterAgreeCandidateEntries',
                    entry.term <= currentTerm'[leader]
             PROVE LogHasTermAt(leader, entry.term, entry.index)'
    BY DEF LeaderCandidateEntryInv
<1>elected. CASE BecomeLeader(leader)
    BY <1>elected, LeaderCompletenessInductionImpliesNewLeaderCompleteness
    DEF NewLeaderCandidateEntryCompleteness
<1>persistent. CASE ~BecomeLeader(leader)
    <2>types. /\ log \in [Server -> Seq(LogEntry)]
                 /\ currentTerm \in [Server -> Nat]
                 /\ state \in [Server -> {Follower, Candidate, Leader}]
        BY DEF LogVarsTypeOK, ServerVarsTypeOK
    <2>before. state[leader] = Leader
        BY <1>persistent, NextNewLeaderShape 
    <2>retained.
        /\ currentTerm'[leader] = currentTerm[leader]
        /\ \A index \in DOMAIN log[leader]:
               /\ index \in DOMAIN log'[leader] /\ log'[leader][index] = log[leader][index]
        BY <2>types, <2>before, NextContinuingLeaderLogShape,
            ClientLogEntryTypeOK, AppendProperties, LenProperties, SMT
    <2>old. CASE entry \in HistoricalEntryKeys
        <3>eligible. entry \in ClusterAgreeCandidateEntries
            BY <2>old, ExistingHistoricalKeysCannotBecomeEligible 
        <3>before. LogHasTermAt(leader, entry.term, entry.index)
            BY <3>eligible, <2>before, <2>retained
            DEF LeaderCandidateEntryInv
        <3> QED BY <3>before, <2>retained DEF LogHasTermAt
    <2>fresh. CASE entry \notin HistoricalEntryKeys
        <3> PICK server \in Server, value \in Value:
                /\ ClientRequest(server, value)
                /\ entry.index = Len(log[server]) + 1
                /\ entry.term = currentTerm[server]
                /\ entry = [index |-> Len(log[server]) + 1, term |-> currentTerm[server]]
            BY <2>fresh, FreshCandidateEntryOriginNext
        <3>key. entry = [index |-> Len(log[server]) + 1, term |-> currentTerm[server]]
            OBVIOUS
        <3>newEntry. [term |-> currentTerm[server], value |-> value] \in LogEntry
            BY <2>types DEF LogEntry
        <3>freshTerm. /\ entry.index = Len(log[server]) + 1 /\ entry.term = currentTerm[server]
            OBVIOUS
        <3>same. CASE server = leader
            BY <3>same, <3>key, <3>freshTerm, <2>types, <3>newEntry,
                AppendProperties, LenProperties, SMT
            DEF ClientRequest, LogHasTermAt
        <3>other. CASE server # leader
            <4>newer. currentTerm[server] < currentTerm[leader]
                <5>serverWon. Won(server, currentTerm[server])
                    BY DEF ActiveLeaderWonInv, ClientRequest
                <5>leaderWon. Won(leader, currentTerm[leader])
                    BY <2>before DEF ActiveLeaderWonInv
                <5>sameTermImpossible. currentTerm[server] # currentTerm[leader]
                    BY <3>other, <5>serverWon, <5>leaderWon, <2>types
                    DEF WonUniqueInv
                <5>termTypes. currentTerm[server] \in Nat /\ currentTerm[leader] \in Nat
                    BY <2>types
                <5> QED BY <5>sameTermImpossible, <5>termTypes,
                    <3>key, <3>freshTerm, <2>retained, SMT
            <4>quorum. Blocking(ClusterMightAgree(Len(log[server]) + 1, currentTerm[server]))
                BY <3>key, <3>freshTerm, Isa
                DEF ClusterAgreeCandidateEntries, Blocking, ClientRequest, ClusterMightAgree, EntryAgreementEvidence, Won, Started, VoteFor, Grant
            <4>won. Won(leader, currentTerm[leader]) BY <2>before DEF ActiveLeaderWonInv
            <4>types. /\ Len(log[server]) \in Nat /\ currentTerm[leader] \in Nat
                       /\ Len(log[server]) + 1 \in Nat
                       /\ Len(log[server]) < Len(log[server]) + 1
                BY <2>types, LenProperties, SMT
            <4>excluded.
                ~Blocking(ClusterMightAgree(Len(log[server]) + 1, currentTerm[server]))
                BY <4>types, <4>newer, <4>won, HistoricalHigherElectionExcludesUncreatedEntry
                DEF ClientRequest
            <4> QED BY <4>excluded, <4>quorum
        <3> QED BY <3>same, <3>other
    <2> QED BY <2>old, <2>fresh
<1> QED BY <1>elected, <1>persistent

LEMMA LeaderCandidateEntryImpliesLeaderClusterAgree ==
    LeaderCandidateEntryInv => LeaderClusterAgreeInv
    BY ClusterAgreeEntriesAreCandidateEntries, SMT
    DEF LeaderClusterAgreeInv, LeaderCandidateEntryInv, LogHasTermAt

LEMMA CandidateAppendPrefixImpliesClusterAgreeAppend ==
    CandidateAppendPrefixInv => ClusterAgreeAppendInv
    BY ClusterAgreeEntriesAreCandidateEntries, SMT
    DEF ClusterAgreeAppendInv, CandidateAppendPrefixInv, AppendRequestPrefixCompatible

---------------------------------------------------------------

THEOREM GrantTermBoundInvariant == Spec => []GrantTermBoundInv
    BY SendInvariantImpliesGrantTermBound, MsgTypeOKInvariant, SendInvariantInvariant, PTL

THEOREM AppendRequestSenderWonInvariant == Spec => []AppendRequestSenderWonInv
    BY AppendRequestSenderWonInit, AppendRequestSenderWonNext,
        MsgTypeOKInvariant, ActiveLeaderWonInvariant, PTL DEF Spec

THEOREM SuccessfulResponseRecipientWonInvariant ==
    Spec => []SuccessfulResponseRecipientWonInv
<1>next.
    /\ MsgTypeOK
    /\ AppendRequestSenderWonInv
    /\ SuccessfulResponseRecipientWonInv
    /\ [Next]_vars
    => SuccessfulResponseRecipientWonInv'
    BY SuccessfulResponseRecipientWonNext
<1> QED BY SuccessfulResponseRecipientWonInit,
        <1>next,
        MsgTypeOKInvariant,
        AppendRequestSenderWonInvariant, PTL
    DEF Spec

THEOREM TermOrderingInvariant == Spec => []LogTermsMonotonic /\ []MessageTermsMonotonic
    BY LogTermsMonotonicInit, MessageTermsMonotonicInit,
        LogTermsMonotonicNext, MessageTermsMonotonicNext,
        LogVarsTypeOKInvariant, ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LeaderVarsTypeOKInvariant, LogTermBoundInvariant, PTL
    DEF Spec

THEOREM HistoricalSameTermBoundaryInvariant ==
    Spec => []HistoricalSameTermBoundaryInv
<1>next.
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ LogTermBoundInv
    /\ EntryEdgeConsistency
    /\ LogTermsMonotonic
    /\ ActiveLeaderTermIndexInv
    /\ AppendRequestRootTerm
    /\ HistoricalSameTermBoundaryInv
    /\ [Next]_vars
    => HistoricalSameTermBoundaryInv'
    BY HistoricalSameTermBoundaryNext
<1> QED BY HistoricalSameTermBoundaryInit,
        <1>next,
        LogVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogElectionInvariant, MessageElectionInvariant,
        ServerVarsTypeOKInvariant, LeaderVarsTypeOKInvariant,
        LogTermBoundInvariant,
        EntryEdgeConsistencyInvariant,
        TermOrderingInvariant,
        ActiveLeaderTermIndexInvariant,
        AppendRequestRootTermInvariant, PTL
    DEF Spec

THEOREM SameTermEntryIntervalsInvariant == Spec => []SameTermEntryIntervalsInv
    BY HistoricalSameTermBoundaryImpliesIntervals,
        LogVarsTypeOKInvariant, HistoricalSameTermBoundaryInvariant, PTL

THEOREM AppendRequestSenderNotCandidateInvariant ==
    Spec => []AppendRequestSenderNotCandidateInv
<1>next.
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ SendInvariant
    /\ AppendRequestSenderNotCandidateInv
    /\ [Next]_vars
    => AppendRequestSenderNotCandidateInv'
    BY AppendSenderNotCandidateNext
<1> QED BY AppendSenderNotCandidateInit,
        <1>next,
        MsgTypeOKInvariant, ServerVarsTypeOKInvariant, SendInvariantInvariant, PTL
    DEF Spec

THEOREM PositiveVoteRequestOriginInvariant == Spec => []PositiveVoteRequestOriginInv
    BY PositiveVoteRequestOriginInit, PositiveVoteRequestOriginNext,
        MsgTypeOKInvariant, ServerVarsTypeOKInvariant,
        MessagesMonotonicNext, PTL DEF Spec

THEOREM CandidateRequestSnapshotInvariant == Spec => []CandidateRequestSnapshotInv
    BY CandidateSnapshotInit, CandidateSnapshotNext,
        MsgTypeOKInvariant, ServerVarsTypeOKInvariant, LogVarsTypeOKInvariant,
        SendInvariantInvariant, PTL DEF Spec

THEOREM ActiveAppendRequestSnapshotInvariant == Spec => []ActiveAppendRequestSnapshotInv
    BY ActiveAppendSnapshotInit, ActiveAppendSnapshotNext,
        AppendRequestSenderNotCandidateInvariant,
        ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LeaderVarsTypeOKInvariant,
        SendInvariantInvariant, RequestIndexBoundInvariant,
        CurrentTermMonotonicNext, PTL
    DEF Spec

THEOREM VoteRequestsUniformInvariant == Spec => []VoteRequestsUniformInv
    BY VoteRequestsUniformInit, VoteRequestsUniformNext,
        MsgTypeOKInvariant, ServerVarsTypeOKInvariant, SendInvariantInvariant,
        PTL DEF Spec

THEOREM RequestAcknowledgmentAnchorInvariant == Spec => []RequestAcknowledgmentAnchorInv
    BY RequestAcknowledgmentAnchorInit, RequestAcknowledgmentAnchorNext,
        LogVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogElectionInvariant, MessageElectionInvariant,
        ServerVarsTypeOKInvariant, LeaderVarsTypeOKInvariant,
        RequestIndexBoundInvariant, MatchIndexBelowNextIndexInvariant,
        NextIndexBoundInvariant, AppendRequestRootTermInvariant,
        ActiveLeaderWonInvariant, WonUniqueInvariant, AppendRequestSenderWonInvariant, PTL
    DEF Spec

THEOREM CandidateReplicaPrefixesProperty == Spec => [][StableCandidateReplicaPrefixes]_vars
    BY CandidateReplicaPrefixesNext,
        CandidateEntryEvidenceRetainedInit, CandidateEntryEvidenceRetainedNext,
        CandidateAppendPrefixInit, CandidateAppendPrefixNext,
        HistoricalNewerBoundaryInit, HistoricalNewerBoundaryNext,
        HistoricalVoteProtectionInit, HistoricalVoteProtectionNext,
        LeaderCandidateEntryInit, LeaderCandidateEntryNext,
        HistoricalBoundaryImpliesCandidateNewerPrefixes,
        PositiveVoteRequestOriginInvariant, CandidateRequestSnapshotInvariant,
        ActiveAppendRequestSnapshotInvariant, VoteRequestsUniformInvariant,
        RequestAcknowledgmentAnchorInvariant,
        WonUniqueInvariant, ActiveLeaderWonInvariant,
        ClusterLogMatchingInvariant, AppendRequestRootTermInvariant,
        CandidateCurrentTermFreeInvariant, TermOrderingInvariant,
        AppendRequestSenderWonInvariant, SuccessfulResponseRecipientWonInvariant,
        HistoricalSameTermBoundaryInvariant, SameTermEntryIntervalsInvariant,
        GrantTermBoundInvariant, ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LeaderVarsTypeOKInvariant,
        LogElectionInvariant, MessageElectionInvariant,
        LogTermBoundInvariant, RequestCommitIndexBoundInvariant,
        ResponseIndexBoundInvariant, RequestIndexBoundInvariant,
        MatchIndexBelowNextIndexInvariant, NextIndexBoundInvariant,
        SendInvariantInvariant, ActiveVotesInvariant,
        CurrentTermMonotonicNext, MessagesMonotonicNext, PTL
    DEF Spec

THEOREM CandidateEntryEvidenceRetainedInvariant == Spec => []CandidateEntryEvidenceRetainedInv
<1>stutter. UNCHANGED vars => StableCandidateReplicaPrefixes
    BY ONLY Zenon DEF vars, StableCandidateReplicaPrefixes, ClusterReplicated
<1> QED BY CandidateEntryEvidenceRetainedInit, CandidateEntryEvidenceRetainedNext,
        CandidateReplicaPrefixesProperty,
        RequestAcknowledgmentAnchorInvariant,
        WonUniqueInvariant, ActiveLeaderWonInvariant,
        AppendRequestRootTermInvariant, SuccessfulResponseRecipientWonInvariant,
        ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LogElectionInvariant, MessageElectionInvariant,
        LeaderVarsTypeOKInvariant, LogTermBoundInvariant,
        RequestCommitIndexBoundInvariant, ResponseIndexBoundInvariant,
        CurrentTermMonotonicNext, <1>stutter, PTL
    DEF Spec

THEOREM HistoricalVoteProtectionInvariant == Spec => []HistoricalVoteProtectionInv
    BY HistoricalVoteProtectionInit, HistoricalVoteProtectionNext,
        CandidateEntryEvidenceRetainedInvariant, PositiveVoteRequestOriginInvariant,
        VoteRequestsUniformInvariant,
        WonUniqueInvariant, AppendRequestRootTermInvariant,
        GrantTermBoundInvariant, TermOrderingInvariant,
        ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LogElectionInvariant, MessageElectionInvariant,
        LeaderVarsTypeOKInvariant,
        CurrentTermMonotonicNext, MessagesMonotonicNext, PTL
    DEF Spec

THEOREM LeaderCandidateEntryInvariant == Spec => []LeaderCandidateEntryInv
    BY LeaderCandidateEntryInit, LeaderCandidateEntryNext,
        HistoricalNewerBoundaryInit, HistoricalNewerBoundaryNext,
        HistoricalBoundaryImpliesCandidateNewerPrefixes,
        CandidateEntryEvidenceRetainedInvariant, HistoricalVoteProtectionInvariant,
        PositiveVoteRequestOriginInvariant, CandidateRequestSnapshotInvariant,
        WonUniqueInvariant, ActiveLeaderWonInvariant, ActiveVotesInvariant,
        AppendRequestRootTermInvariant, SuccessfulResponseRecipientWonInvariant,
        CandidateCurrentTermFreeInvariant, GrantTermBoundInvariant,
        HistoricalSameTermBoundaryInvariant, SameTermEntryIntervalsInvariant,
        TermOrderingInvariant, ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LogElectionInvariant, MessageElectionInvariant,
        LeaderVarsTypeOKInvariant, ResponseIndexBoundInvariant,
        CurrentTermMonotonicNext, PTL
    DEF Spec

THEOREM CandidateAppendPrefixInvariant == Spec => []CandidateAppendPrefixInv
<1>stutter. UNCHANGED vars => StableCandidateReplicaPrefixes
    BY ONLY Zenon DEF vars, StableCandidateReplicaPrefixes, ClusterReplicated
<1> QED BY CandidateAppendPrefixInit, CandidateAppendPrefixNext,
        CandidateReplicaPrefixesProperty,
        CandidateEntryEvidenceRetainedInvariant,
        LeaderCandidateEntryInvariant, ActiveAppendRequestSnapshotInvariant,
        WonUniqueInvariant, ActiveLeaderWonInvariant,
        ClusterLogMatchingInvariant, AppendRequestRootTermInvariant,
        AppendRequestSenderWonInvariant, SuccessfulResponseRecipientWonInvariant,
        GrantTermBoundInvariant, ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LogElectionInvariant, MessageElectionInvariant,
        LeaderVarsTypeOKInvariant, LogTermBoundInvariant,
        ResponseIndexBoundInvariant, RequestIndexBoundInvariant,
        SendInvariantInvariant,
        CurrentTermMonotonicNext, <1>stutter, PTL
    DEF Spec

THEOREM HistoricalNewerEntryBoundaryInvariant == Spec => []HistoricalNewerEntryBoundaryInv
    BY HistoricalNewerBoundaryInit, HistoricalNewerBoundaryNext, LeaderCandidateEntryInvariant,
        WonUniqueInvariant, ActiveLeaderWonInvariant,
        AppendRequestRootTermInvariant, SuccessfulResponseRecipientWonInvariant,
        GrantTermBoundInvariant, TermOrderingInvariant,
        ServerVarsTypeOKInvariant, MsgTypeOKInvariant,
        LogVarsTypeOKInvariant, LogElectionInvariant, MessageElectionInvariant,
        LeaderVarsTypeOKInvariant, ResponseIndexBoundInvariant,
        CurrentTermMonotonicNext, PTL
    DEF Spec

THEOREM CandidateNewerLogPrefixesInvariant == Spec => []CandidateNewerLogPrefixesInv
    BY HistoricalBoundaryImpliesCandidateNewerPrefixes, LogVarsTypeOKInvariant, MsgTypeOKInvariant,
        HistoricalNewerEntryBoundaryInvariant, HistoricalSameTermBoundaryInvariant, PTL

THEOREM NewLeaderCandidateEntryCompletenessProperty ==
    Spec => [][NewLeaderCandidateEntryCompleteness]_vars
    BY LeaderCompletenessInductionImpliesNewLeaderCompleteness,
        PositiveVoteRequestOriginInvariant, CandidateRequestSnapshotInvariant,
        CandidateEntryEvidenceRetainedInvariant, HistoricalVoteProtectionInvariant,
        CandidateNewerLogPrefixesInvariant, SameTermEntryIntervalsInvariant,
        WonUniqueInvariant, CandidateCurrentTermFreeInvariant, GrantTermBoundInvariant,
        LogVarsTypeOKInvariant, MsgTypeOKInvariant, LogElectionInvariant,
        MessageElectionInvariant, ServerVarsTypeOKInvariant, ActiveVotesInvariant, PTL

THEOREM ClusterAgreeSupportInvariant ==
    Spec => /\ []LeaderClusterAgreeInv
            /\ []ClusterAgreeAppendInv
    BY LeaderCandidateEntryImpliesLeaderClusterAgree,
        CandidateAppendPrefixImpliesClusterAgreeAppend,
        LeaderCandidateEntryInvariant, CandidateAppendPrefixInvariant, PTL

THEOREM GrowOnlyClusterAgreeEntries == Spec => [][StableClusterAgreeEntries]_vars
    BY ClusterAgreePrefixesAndMessagesPreserveEntries,
        LogVarsTypeOKInvariant, MessagesMonotonicProperty,
        CandidateReplicaPrefixesProperty, PTL
    DEF vars, StableCandidateReplicaPrefixes, ClusterReplicated
===============================================================
