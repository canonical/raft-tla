------------------ MODULE proof_inductiveinvariant --------------------
\* proof_inductiveinvariant.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS raft, SequenceTheorems, TLAPS, FiniteSetTheorems, proof_library
LOCAL INSTANCE NaturalsInduction

USE ServerOK, NilNotServer, ServerStatesDistinct, MessageTypesDistinct

NextIndexBound ==
    \A i, j \in Server:
        state[i] = Leader =>
            /\ nextIndex[i][j] <= Len(log[i]) + 1
            /\ matchIndex[i][j] <= Len(log[i])

MatchIndexBelowNextIndex ==
    \A i, j \in Server: matchIndex[i][j] < nextIndex[i][j]

\* Once a follower has acknowledged an entry, no further backtracking is needed.
AcknowledgedNextIndexInv ==
    \A i, j \in Server:
        state[i] = Leader /\ matchIndex[i][j] # 0
        => nextIndex[i][j] = matchIndex[i][j] + 1

\* The match index is monotonic during leadership.
MatchIndexMonotonic ==
    \A i \in Server:
        state[i] = Leader /\ state'[i] = Leader
        => /\ \A j \in Server: matchIndex[i][j] <= matchIndex'[i][j]

CurrentTermMonotonic ==
    \A server \in Server:
        currentTerm[server] <= currentTerm'[server]

MessagesMonotonic == messages \subseteq messages'

RequestIndexBound ==
    \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ m.mterm = currentTerm[m.msource]
        /\ state[m.msource] \in {Candidate, Leader}
        => m.mprevLogIndex + Len(m.mentries) <= Len(log[m.msource])

ResponseTermBound ==
    \A m \in messages:
        /\ m.mtype = AppendEntriesResponse
        /\ m.mmatchIndex > 0
        => m.mterm <= currentTerm[m.mdest]

ResponseIndexBound ==
    \A m \in messages:
        /\ m.mtype = AppendEntriesResponse
        /\ m.mterm = currentTerm[m.mdest]
        /\ state[m.mdest] \in {Candidate, Leader}
        => m.mmatchIndex <= Len(log[m.mdest])

Grant(voter, candidate, term) ==
    \E m \in messages:
        /\ m.mtype = RequestVoteResponse
        /\ m.mterm = term
        /\ m.mvoteGranted
        /\ m.msource = voter
        /\ m.mdest = candidate

\* Historical evidence that a candidate started this term, not a self-request.
Started(candidate, term) ==
    \/ Server = {candidate}
    \/ \E m \in messages:
        /\ m.mtype = RequestVoteRequest
        /\ m.mterm = term
        /\ m.msource = candidate

\* Historical vote evidence: election start records the self-vote atomically;
\* positive response messages record votes for peers.
VoteFor(voter, candidate, term) ==
    \/ /\ voter = candidate
       /\ Started(candidate, term)
    \/ Grant(voter, candidate, term)

Won(candidate, term) ==
    /\ candidate \in Server
    /\ \E Q \in Quorum:
        \A voter \in Q: VoteFor(voter, candidate, term)

VoteCurrentInv ==
    \A voter \in Server, candidate \in Server, term \in Nat:
        /\ Server # {voter}
        /\ VoteFor(voter, candidate, term)
        /\ currentTerm[voter] = term
        => votedFor[voter] = candidate

VoteForUniqueInv ==
    \A voter, left, right \in Server, term \in Nat:
        /\ VoteFor(voter, left, term)
        /\ VoteFor(voter, right, term)
        => left = right

ActiveVotesInv ==
    \A candidate \in Server:
        state[candidate] \in {Candidate, Leader} =>
            \A voter \in votesGranted[candidate]:
                VoteFor(voter, candidate, currentTerm[candidate])

LeaderQuorumInv ==
    \A i \in Server:
        state[i] = Leader =>
            \E Q \in Quorum: Q \subseteq votesGranted[i]

OwnerActive(owner, term) ==
    /\ currentTerm[owner] = term
    /\ state[owner] \in {Candidate, Leader}

LogHasTermAt(owner, term, index) ==
    /\ index \in DOMAIN log[owner]
    /\ log[owner][index].term = term

TermOwner(owner, term, index) ==
    /\ Won(owner, term)
    /\ term <= currentTerm[owner]
    /\ OwnerActive(owner, term) => LogHasTermAt(owner, term, index)

LogElectionInv ==
    \A i \in Server:
    \A index \in DOMAIN log[i]:
        \E owner \in Server:
            TermOwner(owner, log[i][index].term, index)

MessageElectionInv ==
    \A m \in messages:
        m.mtype = AppendEntriesRequest =>
        \A index \in DOMAIN m.mentries:
            \E owner \in Server:
                TermOwner(owner, m.mentries[index].term,
                          m.mprevLogIndex + index)

LogTermBoundInv ==
    \A i \in Server:
    \A index \in DOMAIN log[i]:
        log[i][index].term <= currentTerm[i]

MessageTermBoundInv ==
    \A m \in messages:
        m.mtype = AppendEntriesRequest =>
        \A index \in DOMAIN m.mentries:
            m.mentries[index].term <= m.mterm

CommitIndexBound ==
    \A i \in Server: commitIndex[i] <= Len(log[i])

RequestCommitIndexBound ==
    \A m \in messages:
        m.mtype = AppendEntriesRequest =>
            /\ Len(m.mentries) <= 1
            /\ m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries)

ActiveLeaderWonInv ==
    \A leader \in Server: state[leader] = Leader => Won(leader, currentTerm[leader])

TermOwnerMonotonic ==
    \A owner \in Server, term \in Nat, index \in Nat:
        TermOwner(owner, term, index) => TermOwner(owner, term, index)'

InductiveInvariant ==
    /\ TypeOK
    /\ SendInvariant
    /\ MatchIndexBelowNextIndex
    /\ AcknowledgedNextIndexInv
    /\ NextIndexBound
    /\ RequestIndexBound
    /\ ResponseTermBound
    /\ ResponseIndexBound
    /\ VoteCurrentInv
    /\ VoteForUniqueInv
    /\ ActiveVotesInv
    /\ LeaderQuorumInv
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ LogTermBoundInv
    /\ MessageTermBoundInv
    /\ RequestCommitIndexBound

------------------------------------------------------------------------

LEMMA LastTermTypeOK ==
    \A l \in Seq(LogEntry): LastTerm(l) \in Nat
    BY ElementOfSeq, LenProperties DEF LastTerm, LogEntry

LEMMA MessageFieldsTypeOK ==
    \A m \in Message:
        /\ m.mterm \in Nat
        /\ m.msource \in Server
        /\ m.mdest \in Server
        /\ (m.mtype = RequestVoteRequest =>
            /\ m.mlastLogTerm \in Nat
            /\ m.mlastLogIndex \in Nat)
        /\ (m.mtype = RequestVoteResponse => m.mvoteGranted \in BOOLEAN)
        /\ (m.mtype = AppendEntriesRequest =>
            /\ m.mprevLogIndex \in Nat
            /\ m.mprevLogTerm \in Nat
            /\ m.mentries \in Seq(LogEntry)
            /\ m.mcommitIndex \in Nat)
        /\ (m.mtype = AppendEntriesResponse =>
            /\ m.msuccess \in BOOLEAN
            /\ m.mmatchIndex \in Nat)
<1>1. \A m \in Message:
        \/ m \in RequestVoteRequestMessage
        \/ m \in RequestVoteResponseMessage
        \/ m \in AppendEntriesRequestMessage
        \/ m \in AppendEntriesResponseMessage
    BY DEF Message
<1> QED BY <1>1
    DEF RequestVoteRequestMessage, RequestVoteResponseMessage,
        AppendEntriesRequestMessage, AppendEntriesResponseMessage

LEMMA AppendEntriesLastEntryTypeOK ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    => \A i, j \in Server:
        /\ AppendEntriesLastEntry(i, j) \in Nat
        /\ AppendEntriesLastEntry(i, j) <= Len(log[i])
    BY MinTypeOK, LenProperties
    DEF AppendEntriesLastEntry, LeaderVarsTypeOK, LogVarsTypeOK

LEMMA AppendEntriesEntriesTypeOK ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    => \A i, j \in Server:
        AppendEntriesEntries(i, j) \in Seq(LogEntry)
    BY AppendEntriesLastEntryTypeOK, SubSeqTypeOK
    DEF AppendEntriesEntries, LeaderVarsTypeOK, LogVarsTypeOK

LEMMA AppendEntriesMessageTypeOK ==
    /\ TypeOK
    /\ NextIndexBound
    => \A i, j \in Server:
        state[i] = Leader => AppendEntriesMessage(i, j) \in Message
<1>prev_log_index. \A i, j \in Server:
        TypeOK => nextIndex[i][j] - 1 \in Nat
    BY DEF TypeOK, LeaderVarsTypeOK
<1>prev_log_term. \A i, j \in Server:
        TypeOK /\ NextIndexBound /\ state[i] = Leader => AppendEntriesPrevLogTerm(i, j) \in Nat
    BY ElementOfSeq, LenProperties
    DEF AppendEntriesPrevLogTerm, NextIndexBound, TypeOK, LeaderVarsTypeOK, LogVarsTypeOK, LogEntry
<1> QED BY <1>prev_log_index, <1>prev_log_term,
        AppendEntriesLastEntryTypeOK, AppendEntriesEntriesTypeOK, MinTypeOK
    DEF AppendEntriesMessage, TypeOK, ServerVarsTypeOK, LogVarsTypeOK,
        Message, AppendEntriesRequestMessage

LEMMA HandleAppendEntriesRequestPreservesMsgTypeOK ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    => \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        => MsgTypeOK'
<1> SUFFICES ASSUME MsgTypeOK, ServerVarsTypeOK, NEW m \in messages,
                    m.mtype = AppendEntriesRequest,
                    HandleAppendEntriesRequest(m.mdest, m.msource, m)
             PROVE MsgTypeOK'
    OBVIOUS
<1> DEFINE reply(success, matched) ==
        [mtype       |-> AppendEntriesResponse,
         mterm       |-> currentTerm[m.mdest],
         msuccess    |-> success,
         mmatchIndex |-> matched,
         msource     |-> m.mdest,
         mdest       |-> m.msource]
<1>shape. \E success \in BOOLEAN, matched \in {0, m.mprevLogIndex + Len(m.mentries)}:
              Send(reply(success, matched))
    BY DEF HandleAppendEntriesRequest, reply
<1>fields. /\ m.mdest \in Server
           /\ m.msource \in Server
           /\ currentTerm[m.mdest] \in Nat
           /\ {0, m.mprevLogIndex + Len(m.mentries)} \subseteq Nat
    BY LenProperties
    DEF MsgTypeOK, ServerVarsTypeOK, Message, RequestVoteRequestMessage,
        RequestVoteResponseMessage, AppendEntriesRequestMessage,
        AppendEntriesResponseMessage
<1>typed. \A success \in BOOLEAN, matched \in {0, m.mprevLogIndex + Len(m.mentries)}:
              reply(success, matched) \in Message
    BY <1>fields DEF reply, Message, AppendEntriesResponseMessage
<1> QED BY <1>shape, <1>typed DEF Send, MsgTypeOK, WithMessage, WithMessages

LEMMA MsgTypeOKNext ==
    /\ TypeOK
    /\ NextIndexBound
    /\ [Next]_vars
    => MsgTypeOK'
<1> SUFFICES ASSUME TypeOK, NextIndexBound, [Next]_vars PROVE MsgTypeOK'
    OBVIOUS
<1>frame. CASE UNCHANGED messages
    BY <1>frame DEF TypeOK, MsgTypeOK
<1>timeout. \A i \in Server: Timeout(i) => MsgTypeOK'
    <2> SUFFICES ASSUME NEW i \in Server, Timeout(i) PROVE MsgTypeOK'
        OBVIOUS
    <2>requests. RequestVoteRequests(i, currentTerm[i] + 1) \subseteq Message
        BY LastTermTypeOK, LenProperties
        DEF TypeOK, ServerVarsTypeOK, LogVarsTypeOK,
            RequestVoteRequests, Message, RequestVoteRequestMessage
    <2> QED BY <2>requests DEF TypeOK, Timeout, MsgTypeOK, WithMessages
<1>append. CASE \E i, j \in Server: AppendEntries(i, j)
    BY <1>append, AppendEntriesMessageTypeOK
    DEF AppendEntries, Send, TypeOK, MsgTypeOK, WithMessage, WithMessages
<1>receive. CASE \E m \in messages: Receive(m)
    <2>vote_request. \A m \in messages:
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => MsgTypeOK'
        BY MessageFieldsTypeOK
        DEF HandleRequestVoteRequest, Send, WithMessage, WithMessages, VoteGrant, LogUpToDate,
            TypeOK, MsgTypeOK, ServerVarsTypeOK, Message, RequestVoteRequestMessage,
            RequestVoteResponseMessage, AppendEntriesRequestMessage, AppendEntriesResponseMessage
    <2> QED BY <1>receive, <2>vote_request, HandleAppendEntriesRequestPreservesMsgTypeOK
        DEF UpdateTerm, HandleRequestVoteResponse, HandleAppendEntriesResponse,
            Receive, HandleMsg, TypeOK, MsgTypeOK
<1> QED BY <1>frame, <1>timeout, <1>append, <1>receive
    DEF Next, vars, Restart, BecomeLeader, ClientRequest, AdvanceCommitIndex, LeaderStepDown

LEMMA ServerAndCandidateVarsTypeOKNext ==
    /\ TypeOK
    /\ [Next]_vars
    => ServerVarsTypeOK' /\ CandidateVarsTypeOK'
    BY DEF Next, vars, Timeout, Restart, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, AppendEntries, LeaderStepDown, Receive, UpdateTerm,
        HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse,
        TypeOK, MsgTypeOK, ServerVarsTypeOK, CandidateVarsTypeOK,
        Message, RequestVoteRequestMessage, RequestVoteResponseMessage,
        AppendEntriesRequestMessage, AppendEntriesResponseMessage

LEMMA LeaderVarsTypeOKNext ==
    /\ TypeOK
    /\ [Next]_vars
    => LeaderVarsTypeOK'
<1> USE DEF TypeOK, MsgTypeOK, LeaderVarsTypeOK, LogVarsTypeOK
<1>restart. \A i \in Server:
        TypeOK /\ Restart(i) => LeaderVarsTypeOK'
    BY DEF Restart
<1>frame. TypeOK /\ UNCHANGED <<nextIndex, matchIndex>> => LeaderVarsTypeOK'
    OBVIOUS
<1>leader. \A i \in Server:
        TypeOK /\ BecomeLeader(i) => LeaderVarsTypeOK'
    <2>length. \A i \in Server:
            TypeOK =>
                /\ Len(log[i]) \in Nat
                /\ Len(log[i]) + 1 \in Nat \ {0}
        BY LenProperties DEF TypeOK, LogVarsTypeOK
    <2> SUFFICES ASSUME NEW i \in Server, TypeOK, BecomeLeader(i)
                 PROVE LeaderVarsTypeOK'
        OBVIOUS
    <2>next. nextIndex' = [nextIndex EXCEPT ![i] =
                              [j \in Server |-> Len(log[i]) + 1]]
        BY DEF BecomeLeader
    <2>match. matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
        BY DEF BecomeLeader
    <2>next_type. nextIndex' \in [Server -> [Server -> Nat \ {0}]]
        BY ONLY <2>next, <2>length, i \in Server,
                nextIndex \in [Server -> [Server -> Nat \ {0}]], TypeOK, SMT
    <2>match_type. matchIndex' \in [Server -> [Server -> Nat]]
        BY ONLY <2>match, i \in Server,
                matchIndex \in [Server -> [Server -> Nat]], SMT
    <2> QED BY <2>next_type, <2>match_type DEF LeaderVarsTypeOK
<1>receive. \A m \in messages:
        TypeOK /\ Receive(m) => LeaderVarsTypeOK'
    <2>response. \A m \in messages:
        /\ TypeOK
        /\ m.mtype = AppendEntriesResponse
        /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
        => LeaderVarsTypeOK'
        <3> SUFFICES ASSUME NEW m \in messages, TypeOK,
                            m.mtype = AppendEntriesResponse,
                            HandleAppendEntriesResponse(m.mdest, m.msource, m)
                     PROVE LeaderVarsTypeOK'
            OBVIOUS
        <3>fields. /\ m.mdest \in Server /\ m.msource \in Server
                    /\ m.mmatchIndex \in Nat
            BY MessageFieldsTypeOK DEF TypeOK, MsgTypeOK
        <3>indexes. /\ nextIndex[m.mdest][m.msource] \in Nat \ {0}
                     /\ matchIndex[m.mdest][m.msource] \in Nat
            BY <3>fields DEF TypeOK, LeaderVarsTypeOK
        <3>backtrack. Max({nextIndex[m.mdest][m.msource] - 1,
                          matchIndex[m.mdest][m.msource] + 1}) \in Nat \ {0}
            BY ONLY <3>indexes, MaxTypeOK, SMT
        <3>success. CASE m.msuccess
            <4>shape. \/ UNCHANGED <<nextIndex, matchIndex>>
                       \/ /\ nextIndex' = [nextIndex EXCEPT
                                              ![m.mdest][m.msource] = m.mmatchIndex + 1]
                          /\ matchIndex' = [matchIndex EXCEPT
                                               ![m.mdest][m.msource] = m.mmatchIndex]
                BY <3>success DEF HandleAppendEntriesResponse
            <4>next. nextIndex' \in [Server -> [Server -> Nat \ {0}]]
                BY ONLY <3>fields, <4>shape,
                        nextIndex \in [Server -> [Server -> Nat \ {0}]], SMT
            <4>match. matchIndex' \in [Server -> [Server -> Nat]]
                BY ONLY <3>fields, <4>shape,
                        matchIndex \in [Server -> [Server -> Nat]], SMT
            <4> QED BY <4>next, <4>match DEF LeaderVarsTypeOK
        <3>failure. CASE ~m.msuccess
            <4> QED BY ONLY <3>fields, <3>backtrack, <3>failure,
                    nextIndex \in [Server -> [Server -> Nat \ {0}]],
                    matchIndex \in [Server -> [Server -> Nat]],
                    HandleAppendEntriesResponse(m.mdest, m.msource, m), SMT
                DEF HandleAppendEntriesResponse, LeaderVarsTypeOK
        <3> QED BY <3>success, <3>failure
    <2> QED BY <2>response, <1>frame
        DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
            HandleRequestVoteResponse, HandleAppendEntriesRequest
<1> QED BY <1>frame, <1>restart, <1>leader, <1>receive
    DEF Next, vars, Timeout, ClientRequest, AdvanceCommitIndex, AppendEntries, LeaderStepDown

LEMMA AgreeIndexesTypeOK ==
    LogVarsTypeOK => \A i \in Server:
        /\ Len(log[i]) \in Nat
        /\ AgreeIndexes(i) \in SUBSET (0..Len(log[i]))
BY LenProperties
DEF AgreeIndexes, LogVarsTypeOK

LEMMA MaxAgreeIndexesTypeOK ==
    LogVarsTypeOK => \A i \in Server:
        AgreeIndexes(i) # {} =>
            /\ Max(AgreeIndexes(i)) \in AgreeIndexes(i)
            /\ Max(AgreeIndexes(i)) \in Nat
BY AgreeIndexesTypeOK, MaxOfBoundedNatSet

LEMMA ClientLogEntryTypeOK ==
    ServerVarsTypeOK => \A i \in Server, v \in Value:
        [term |-> currentTerm[i], value |-> v] \in LogEntry
BY DEF ServerVarsTypeOK, LogEntry

LEMMA HandleAppendEntriesRequestPreservesLogVarsTypeOK ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    => \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        => LogVarsTypeOK'
<1> SUFFICES ASSUME NEW m \in messages, ServerVarsTypeOK, LogVarsTypeOK,
                    MsgTypeOK, m.mtype = AppendEntriesRequest,
                    HandleAppendEntriesRequest(m.mdest, m.msource, m)
             PROVE LogVarsTypeOK'
    OBVIOUS
<1>request. m \in AppendEntriesRequestMessage
    BY DEF MsgTypeOK, Message, RequestVoteRequestMessage,
        RequestVoteResponseMessage, AppendEntriesRequestMessage,
        AppendEntriesResponseMessage
<1>entry. m.mentries # << >> => m.mentries[1] \in LogEntry
    BY <1>request, EmptySeq, ElementOfSeq DEF AppendEntriesRequestMessage
<1>append. /\ m.mentries # << >>
           /\ m.mprevLogIndex <= Len(log[m.mdest])
           => Append(SubSeq(log[m.mdest], 1, m.mprevLogIndex), m.mentries[1])
                \in Seq(LogEntry)
    BY <1>request, <1>entry, AppendProperties, SubSeqTypeOK
    DEF LogVarsTypeOK, AppendEntriesRequestMessage
<1> QED BY <1>request, <1>append
    DEF HandleAppendEntriesRequest, LogVarsTypeOK, AppendEntriesRequestMessage

LEMMA LogVarsTypeOKNext ==
    /\ TypeOK
    /\ [Next]_vars
    => LogVarsTypeOK'
<1> USE DEF TypeOK, LogVarsTypeOK
<1>frame. TypeOK /\ UNCHANGED <<log, commitIndex>> => LogVarsTypeOK'
    OBVIOUS
<1>restart. \A i \in Server:
        TypeOK /\ Restart(i) => LogVarsTypeOK'
    BY DEF Restart
<1>client_request. \A i \in Server, v \in Value:
        TypeOK /\ ClientRequest(i, v) => LogVarsTypeOK'
    BY ONLY ClientLogEntryTypeOK, AppendProperties, SMT
    DEF TypeOK, LogVarsTypeOK, ClientRequest
<1>commit. \A i \in Server:
        TypeOK /\ AdvanceCommitIndex(i) => LogVarsTypeOK'
    BY MaxAgreeIndexesTypeOK DEF AdvanceCommitIndex, NewCommitIndex, TypeOK, LogVarsTypeOK
<1>receive. \A m \in messages:
        TypeOK /\ Receive(m) => LogVarsTypeOK'
    BY HandleAppendEntriesRequestPreservesLogVarsTypeOK
    DEF Receive, HandleMsg, UpdateTerm, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesResponse
<1> QED BY <1>frame, <1>restart, <1>client_request, <1>commit, <1>receive
    DEF Next, vars, Timeout, BecomeLeader, AppendEntries, LeaderStepDown

LEMMA TypeOKInit == Init => TypeOK
    BY DEF Init, InitServerVars, InitCandidateVars, InitLeaderVars, InitLogVars,
        TypeOK, MsgTypeOK, ServerVarsTypeOK, CandidateVarsTypeOK, LeaderVarsTypeOK,
        LogVarsTypeOK

LEMMA TypeOKNext ==
    /\ TypeOK
    /\ NextIndexBound
    /\ [Next]_vars
    => TypeOK'
    BY MsgTypeOKNext, ServerAndCandidateVarsTypeOKNext,
        LeaderVarsTypeOKNext, LogVarsTypeOKNext
        DEF TypeOK

LEMMA RequestCommitIndexBoundInit == Init => RequestCommitIndexBound
    BY SMT DEF Init, RequestCommitIndexBound

LEMMA RequestCommitIndexBoundNext ==
    /\ TypeOK
    /\ NextIndexBound
    /\ RequestCommitIndexBound
    /\ [Next]_vars
    => RequestCommitIndexBound'
<1> USE
    DEF TypeOK, MsgTypeOK, RequestCommitIndexBound
<1>stutter. RequestCommitIndexBound /\ UNCHANGED vars => RequestCommitIndexBound'
    BY SMT DEF vars
<1>append_entries. \A i, j \in Server:
        /\ TypeOK
        /\ NextIndexBound
        /\ RequestCommitIndexBound
        /\ AppendEntries(i, j)
        => RequestCommitIndexBound'
    <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server,
                        TypeOK, NextIndexBound, RequestCommitIndexBound, AppendEntries(i, j)
                 PROVE RequestCommitIndexBound'
        OBVIOUS
    <2>leader. state[i] = Leader BY DEF AppendEntries
    <2>types. /\ log[i] \in Seq(LogEntry)
              /\ Len(log[i]) \in Nat
              /\ nextIndex[i][j] \in Nat \ {0}
              /\ commitIndex[i] \in Nat
              /\ nextIndex[i][j] <= Len(log[i]) + 1
        BY <2>leader, LenProperties, SMT DEF TypeOK, LogVarsTypeOK, LeaderVarsTypeOK, NextIndexBound
    <2>last. /\ AppendEntriesLastEntry(i, j) \in Nat
             /\ AppendEntriesLastEntry(i, j) <= nextIndex[i][j]
             /\ AppendEntriesLastEntry(i, j) <= Len(log[i])
             /\ nextIndex[i][j] - 1 <= AppendEntriesLastEntry(i, j)
        BY <2>types, MinTypeOK, SMT DEF AppendEntriesLastEntry, Min
    <2>length. Len(AppendEntriesEntries(i, j)) =
                  AppendEntriesLastEntry(i, j) - nextIndex[i][j] + 1
        BY <2>types, <2>last, SubSeqProperties, SMT DEF AppendEntriesEntries
    <2>minimum. Min({commitIndex[i], AppendEntriesLastEntry(i, j)}) <=
                    AppendEntriesLastEntry(i, j)
        BY <2>types, <2>last, MinTypeOK, SMT
    <2>bounds. /\ Len(AppendEntriesEntries(i, j)) <= 1
               /\ Min({commitIndex[i], AppendEntriesLastEntry(i, j)}) <=
                    nextIndex[i][j] - 1 + Len(AppendEntriesEntries(i, j))
        BY <2>types, <2>last, <2>length, <2>minimum, SMT
    <2> QED BY <2>bounds, SMT
        DEF AppendEntries, AppendEntriesMessage, Send, WithMessage, WithMessages
<1>others.
        /\ TypeOK
        /\ RequestCommitIndexBound
        /\ \/ \E i \in Server: Restart(i)
           \/ \E i \in Server: Timeout(i)
           \/ \E i \in Server: BecomeLeader(i)
           \/ \E i \in Server, v \in Value: ClientRequest(i, v)
           \/ \E i \in Server: AdvanceCommitIndex(i)
           \/ \E i \in Server: LeaderStepDown(i)
           \/ \E m \in messages: Receive(m)
        => RequestCommitIndexBound'
    BY SMT
    DEF Restart, Timeout, BecomeLeader, ClientRequest, AdvanceCommitIndex,
        LeaderStepDown, Receive, UpdateTerm, HandleMsg,
        HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse,
        Send, WithMessage, WithMessages, RequestVoteRequests
<1> QED BY <1>stutter, <1>append_entries, <1>others, SMT DEF Next

LEMMA InductiveInvariantInit == Init => InductiveInvariant
    BY TypeOKInit, RequestCommitIndexBoundInit
    DEF InductiveInvariant, MatchIndexBelowNextIndex, AcknowledgedNextIndexInv,
        SendInvariant, NextIndexBound, RequestIndexBound,
        ResponseTermBound, ResponseIndexBound, Grant, Started,
        ActiveVotesInv, LeaderQuorumInv, LogElectionInv, MessageElectionInv,
        VoteCurrentInv, VoteForUniqueInv, VoteFor,
        LogTermBoundInv, MessageTermBoundInv, Init, InitServerVars,
        InitCandidateVars, InitLeaderVars, InitLogVars

LEMMA UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex ==
    /\ MatchIndexBelowNextIndex
    /\ UNCHANGED <<nextIndex, matchIndex>>
    => MatchIndexBelowNextIndex'
    BY DEF MatchIndexBelowNextIndex

LEMMA MatchIndexBelowNextIndexNext ==
    /\ TypeOK
    /\ MatchIndexBelowNextIndex
    /\ [Next]_vars
    => MatchIndexBelowNextIndex'
<1> USE DEF TypeOK, LeaderVarsTypeOK
<1>stutter. MatchIndexBelowNextIndex /\ UNCHANGED vars
        => MatchIndexBelowNextIndex'
    BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex DEF vars
<1>restart. \A i \in Server:
        TypeOK /\ MatchIndexBelowNextIndex /\ Restart(i)
        => MatchIndexBelowNextIndex'
    <2> SUFFICES ASSUME NEW i \in Server, TypeOK,
                        MatchIndexBelowNextIndex, Restart(i)
                 PROVE MatchIndexBelowNextIndex'
        OBVIOUS
    <2>shape. /\ nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]
               /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
        BY DEF Restart
    <2> SUFFICES ASSUME NEW leader \in Server, NEW peer \in Server
                 PROVE matchIndex'[leader][peer] < nextIndex'[leader][peer]
        BY DEF MatchIndexBelowNextIndex
    <2>same. CASE leader = i
        <3>entries. /\ matchIndex'[leader][peer] = 0
                     /\ nextIndex'[leader][peer] = 1
            BY ONLY <2>shape, <2>same, i \in Server, peer \in Server,
                    nextIndex \in [Server -> [Server -> Nat \ {0}]],
                    matchIndex \in [Server -> [Server -> Nat]], SMT
        <3> QED BY ONLY <3>entries, SMT
    <2>other. CASE leader # i
        <3>entries. /\ matchIndex'[leader][peer] = matchIndex[leader][peer]
                     /\ nextIndex'[leader][peer] = nextIndex[leader][peer]
            BY ONLY <2>shape, <2>other, leader \in Server, peer \in Server,
                    nextIndex \in [Server -> [Server -> Nat \ {0}]],
                    matchIndex \in [Server -> [Server -> Nat]], SMT
        <3>bound. matchIndex[leader][peer] < nextIndex[leader][peer]
            BY DEF MatchIndexBelowNextIndex
        <3> QED BY ONLY <3>entries, <3>bound
    <2> QED BY <2>same, <2>other
<1>timeout. \A i \in Server:
        MatchIndexBelowNextIndex /\ Timeout(i)
        => MatchIndexBelowNextIndex'
    BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex DEF Timeout
<1>leader. \A i \in Server:
        TypeOK /\ MatchIndexBelowNextIndex /\ BecomeLeader(i)
        => MatchIndexBelowNextIndex'
    <2> SUFFICES ASSUME NEW i \in Server, TypeOK,
                        MatchIndexBelowNextIndex, BecomeLeader(i)
                 PROVE MatchIndexBelowNextIndex'
        OBVIOUS
    <2>length. Len(log[i]) \in Nat
        BY LenProperties DEF TypeOK, LogVarsTypeOK
    <2>shape. /\ nextIndex' = [nextIndex EXCEPT
                                 ![i] = [j \in Server |-> Len(log[i]) + 1]]
               /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
        BY DEF BecomeLeader
    <2> QED BY ONLY <2>shape, <2>length, i \in Server, MatchIndexBelowNextIndex,
            nextIndex \in [Server -> [Server -> Nat \ {0}]],
            matchIndex \in [Server -> [Server -> Nat]], TypeOK, SMT
        DEF MatchIndexBelowNextIndex
<1>client_request. \A i \in Server, v \in Value:
        MatchIndexBelowNextIndex /\ ClientRequest(i, v)
        => MatchIndexBelowNextIndex'
    BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex DEF ClientRequest
<1>commit. \A i \in Server:
        MatchIndexBelowNextIndex /\ AdvanceCommitIndex(i)
        => MatchIndexBelowNextIndex'
    BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex
    DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        MatchIndexBelowNextIndex /\ AppendEntries(i, j)
        => MatchIndexBelowNextIndex'
    BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex DEF AppendEntries
<1>step_down. \A i \in Server:
        MatchIndexBelowNextIndex /\ LeaderStepDown(i)
        => MatchIndexBelowNextIndex'
    BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex DEF LeaderStepDown
<1>receive. \A m \in messages:
        TypeOK /\ MatchIndexBelowNextIndex /\ Receive(m)
        => MatchIndexBelowNextIndex'
    <2>update_term. \A m \in messages:
            MatchIndexBelowNextIndex /\ UpdateTerm(m.mdest, m.msource, m)
            => MatchIndexBelowNextIndex'
        BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex DEF UpdateTerm
    <2>request_vote_request. \A m \in messages:
            /\ MatchIndexBelowNextIndex
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => MatchIndexBelowNextIndex'
        BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex
        DEF HandleRequestVoteRequest
    <2>request_vote_response. \A m \in messages:
            /\ MatchIndexBelowNextIndex
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => MatchIndexBelowNextIndex'
        BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex
        DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ MatchIndexBelowNextIndex
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => MatchIndexBelowNextIndex'
        BY UnchangedLeaderVarsPreservesMatchIndexBelowNextIndex
        DEF HandleAppendEntriesRequest
    <2>append_entries_response. \A m \in messages:
            /\ TypeOK
            /\ MatchIndexBelowNextIndex
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => MatchIndexBelowNextIndex'
        <3> SUFFICES ASSUME NEW m \in messages, TypeOK,
                            MatchIndexBelowNextIndex,
                            m.mtype = AppendEntriesResponse,
                            HandleAppendEntriesResponse(m.mdest, m.msource, m)
                     PROVE MatchIndexBelowNextIndex'
            OBVIOUS
        <3>fields. /\ m.mdest \in Server /\ m.msource \in Server
                    /\ m.mmatchIndex \in Nat
            BY MessageFieldsTypeOK DEF TypeOK, MsgTypeOK
        <3>indexes. /\ nextIndex[m.mdest][m.msource] \in Nat \ {0}
                     /\ matchIndex[m.mdest][m.msource] \in Nat
            BY <3>fields DEF TypeOK, LeaderVarsTypeOK
        <3>backtrack. matchIndex[m.mdest][m.msource] <
            Max({nextIndex[m.mdest][m.msource] - 1,
                 matchIndex[m.mdest][m.msource] + 1})
            BY ONLY <3>indexes, MaxTypeOK, SMT
        <3>shape.
            \/ UNCHANGED <<nextIndex, matchIndex>>
            \/ /\ nextIndex' = [nextIndex EXCEPT
                                   ![m.mdest][m.msource] = m.mmatchIndex + 1]
               /\ matchIndex' = [matchIndex EXCEPT
                                    ![m.mdest][m.msource] = m.mmatchIndex]
            \/ /\ nextIndex' = [nextIndex EXCEPT ![m.mdest][m.msource] =
                       Max({nextIndex[m.mdest][m.msource] - 1,
                            matchIndex[m.mdest][m.msource] + 1})]
               /\ UNCHANGED matchIndex
            BY DEF HandleAppendEntriesResponse
        <3> SUFFICES ASSUME NEW leader \in Server, NEW peer \in Server
                     PROVE matchIndex'[leader][peer] < nextIndex'[leader][peer]
            BY DEF MatchIndexBelowNextIndex
        <3>same. CASE leader = m.mdest /\ peer = m.msource
            <4>entries.
                \/ /\ matchIndex'[leader][peer] = matchIndex[leader][peer]
                   /\ nextIndex'[leader][peer] = nextIndex[leader][peer]
                \/ /\ matchIndex'[leader][peer] = m.mmatchIndex
                   /\ nextIndex'[leader][peer] = m.mmatchIndex + 1
                \/ /\ matchIndex'[leader][peer] = matchIndex[leader][peer]
                   /\ nextIndex'[leader][peer] =
                       Max({nextIndex[leader][peer] - 1, matchIndex[leader][peer] + 1})
                BY ONLY <3>shape, <3>same, <3>fields,
                        nextIndex \in [Server -> [Server -> Nat \ {0}]],
                        matchIndex \in [Server -> [Server -> Nat]], SMT
            <4>bound. matchIndex[leader][peer] < nextIndex[leader][peer]
                BY DEF MatchIndexBelowNextIndex
            <4> QED BY ONLY <4>entries, <4>bound, <3>fields, <3>backtrack, <3>same, SMT
        <3>other. CASE leader # m.mdest \/ peer # m.msource
            <4>entries. /\ matchIndex'[leader][peer] = matchIndex[leader][peer]
                         /\ nextIndex'[leader][peer] = nextIndex[leader][peer]
                BY ONLY <3>shape, <3>other, <3>fields,
                        leader \in Server, peer \in Server,
                        nextIndex \in [Server -> [Server -> Nat \ {0}]],
                        matchIndex \in [Server -> [Server -> Nat]], SMT
            <4>bound. matchIndex[leader][peer] < nextIndex[leader][peer]
                BY DEF MatchIndexBelowNextIndex
            <4> QED BY ONLY <4>entries, <4>bound
        <3> QED BY <3>same, <3>other
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response
        DEF Receive, HandleMsg
<1> QED BY <1>stutter, <1>restart, <1>timeout, <1>leader,
    <1>client_request, <1>commit, <1>append_entries, <1>step_down,
    <1>receive
    DEF Next, vars

LEMMA AcknowledgedNextIndexInvNext ==
    /\ TypeOK
    /\ AcknowledgedNextIndexInv
    /\ [Next]_vars
    => AcknowledgedNextIndexInv'
<1> SUFFICES ASSUME TypeOK, AcknowledgedNextIndexInv, [Next]_vars
             PROVE AcknowledgedNextIndexInv'
    OBVIOUS
<1>frame. CASE /\ UNCHANGED <<nextIndex, matchIndex>>
               /\ \A i \in Server: state'[i] = Leader => state[i] = Leader
    BY <1>frame DEF AcknowledgedNextIndexInv
<1>restart. CASE \E i \in Server: Restart(i)
    BY <1>restart, SMT
    DEF Restart, TypeOK, LeaderVarsTypeOK, ServerVarsTypeOK, AcknowledgedNextIndexInv
<1>leader. CASE \E i \in Server: BecomeLeader(i)
    BY <1>leader, SMT
    DEF BecomeLeader, TypeOK, LeaderVarsTypeOK, ServerVarsTypeOK, AcknowledgedNextIndexInv
<1>response.
    ASSUME NEW m \in messages, m.mtype = AppendEntriesResponse,
           HandleAppendEntriesResponse(m.mdest, m.msource, m)
    PROVE AcknowledgedNextIndexInv'
    <2> USE <1>response DEF TypeOK, LeaderVarsTypeOK, AcknowledgedNextIndexInv
    <2>types. /\ m.mdest \in Server /\ m.msource \in Server
              /\ m.mmatchIndex \in Nat /\ m.msuccess \in BOOLEAN
        BY MessageFieldsTypeOK, SMT DEF MsgTypeOK
    <2>advance. CASE /\ m.msuccess
                     /\ m.mmatchIndex > matchIndex[m.mdest][m.msource]
        <3>shape. /\ nextIndex' = [nextIndex EXCEPT
                                     ![m.mdest][m.msource] = m.mmatchIndex + 1]
                  /\ matchIndex' = [matchIndex EXCEPT
                                      ![m.mdest][m.msource] = m.mmatchIndex]
                  /\ UNCHANGED state
            BY <2>advance DEF HandleAppendEntriesResponse
        <3> SUFFICES ASSUME NEW leader \in Server, NEW peer \in Server,
                            state'[leader] = Leader, matchIndex'[leader][peer] # 0
                     PROVE nextIndex'[leader][peer] = matchIndex'[leader][peer] + 1
            BY DEF AcknowledgedNextIndexInv
        <3>same. CASE leader = m.mdest /\ peer = m.msource
            <4>entries. /\ nextIndex'[leader][peer] = m.mmatchIndex + 1
                         /\ matchIndex'[leader][peer] = m.mmatchIndex
                BY ONLY <3>shape, <3>same, <2>types,
                        nextIndex \in [Server -> [Server -> Nat \ {0}]],
                        matchIndex \in [Server -> [Server -> Nat]], SMT
            <4> QED BY ONLY <4>entries
        <3>other. CASE leader # m.mdest \/ peer # m.msource
            <4>entries. /\ nextIndex'[leader][peer] = nextIndex[leader][peer]
                         /\ matchIndex'[leader][peer] = matchIndex[leader][peer]
                         /\ state'[leader] = state[leader]
                BY ONLY <3>shape, <3>other, <2>types,
                        leader \in Server, peer \in Server,
                        nextIndex \in [Server -> [Server -> Nat \ {0}]],
                        matchIndex \in [Server -> [Server -> Nat]], SMT
            <4>bound. nextIndex[leader][peer] = matchIndex[leader][peer] + 1
                BY <4>entries DEF AcknowledgedNextIndexInv
            <4> QED BY ONLY <4>entries, <4>bound
        <3> QED BY <3>same, <3>other
    <2>keep. CASE /\ m.msuccess
                  /\ m.mmatchIndex <= matchIndex[m.mdest][m.msource]
        BY <2>keep, <2>types, SMT DEF HandleAppendEntriesResponse
    <2>backtrack. CASE ~m.msuccess
        <3>indexes. /\ nextIndex[m.mdest][m.msource] \in Nat \ {0}
                     /\ matchIndex[m.mdest][m.msource] \in Nat
            BY <2>types DEF TypeOK, LeaderVarsTypeOK
        <3>acknowledged. matchIndex[m.mdest][m.msource] # 0 =>
            nextIndex[m.mdest][m.msource] = matchIndex[m.mdest][m.msource] + 1
            BY <2>types DEF HandleAppendEntriesResponse, AcknowledgedNextIndexInv
        <3>maximum. matchIndex[m.mdest][m.msource] # 0 =>
            Max({nextIndex[m.mdest][m.msource] - 1,
                 matchIndex[m.mdest][m.msource] + 1}) =
                    matchIndex[m.mdest][m.msource] + 1
            BY ONLY <3>indexes, <3>acknowledged, MaxTypeOK, MaxUpperBound, SMT
        <3>shape. /\ nextIndex' = [nextIndex EXCEPT ![m.mdest][m.msource] =
                          Max({nextIndex[m.mdest][m.msource] - 1,
                               matchIndex[m.mdest][m.msource] + 1})]
                  /\ UNCHANGED <<matchIndex, state>>
            BY <2>backtrack DEF HandleAppendEntriesResponse
        <3> QED BY ONLY <2>types, <3>shape, <3>maximum,
                AcknowledgedNextIndexInv,
                nextIndex \in [Server -> [Server -> Nat \ {0}]],
                matchIndex \in [Server -> [Server -> Nat]], SMT
            DEF AcknowledgedNextIndexInv
    <2> QED BY <2>advance, <2>keep, <2>backtrack, <2>types, SMT
<1>receive. CASE \E m \in messages: Receive(m)
    <2> SUFFICES ASSUME NEW m \in messages, Receive(m) PROVE AcknowledgedNextIndexInv'
        BY <1>receive
    <2>shape. \/ /\ UNCHANGED <<nextIndex, matchIndex>>
                 /\ \A i \in Server: state'[i] = Leader => state[i] = Leader
              \/ /\ m.mtype = AppendEntriesResponse
                 /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
        BY MessageFieldsTypeOK, SMT
        DEF TypeOK, MsgTypeOK, ServerVarsTypeOK, Receive, HandleMsg, UpdateTerm,
            HandleRequestVoteRequest, HandleRequestVoteResponse, HandleAppendEntriesRequest
    <2> QED BY <2>shape, <1>frame, <1>response
<1>coverage.
    \/ /\ UNCHANGED <<nextIndex, matchIndex>>
       /\ \A i \in Server: state'[i] = Leader => state[i] = Leader
    \/ \E i \in Server: Restart(i)
    \/ \E i \in Server: BecomeLeader(i)
    \/ \E m \in messages: Receive(m)
    <2>demotion. (\E i \in Server: Timeout(i) \/ LeaderStepDown(i)) =>
        /\ UNCHANGED <<nextIndex, matchIndex>>
        /\ \A i \in Server: state'[i] = Leader => state[i] = Leader
        BY ONLY TypeOK, ServerStatesDistinct, SMT
        DEF TypeOK, ServerVarsTypeOK, Timeout, LeaderStepDown
    <2> QED BY ONLY <2>demotion, [Next]_vars, SMT
        DEF Next, vars, ClientRequest, AdvanceCommitIndex, AppendEntries
<1> QED BY <1>coverage, <1>frame, <1>restart, <1>leader, <1>receive

LEMMA ClientRequestLogLengthsShape ==
    /\ LogVarsTypeOK
    /\ ServerVarsTypeOK
    => \A i \in Server, v \in Value:
        ClientRequest(i, v) => \A k \in Server: Len(log[k]) <= Len(log'[k])
<1> SUFFICES ASSUME NEW i \in Server, NEW v \in Value,
                    ServerVarsTypeOK, LogVarsTypeOK, ClientRequest(i, v), NEW k \in Server
             PROVE Len(log[k]) <= Len(log'[k])
    OBVIOUS
<1>types. /\ log[i] \in Seq(LogEntry)
           /\ [term |-> currentTerm[i], value |-> v] \in LogEntry
    BY ClientLogEntryTypeOK DEF LogVarsTypeOK
<1>length. Len(Append(log[i], [term |-> currentTerm[i], value |-> v])) =
                Len(log[i]) + 1
    BY ONLY <1>types, AppendProperties
<1>shape. log' = [log EXCEPT ![i] =
                    Append(log[i], [term |-> currentTerm[i], value |-> v])]
    BY DEF ClientRequest
<1> QED BY ONLY <1>shape, <1>length, i \in Server, k \in Server,
        LogVarsTypeOK, LenProperties, SMT DEF LogVarsTypeOK

LEMMA TimeoutCurrentTermShape ==
    ServerVarsTypeOK => \A i \in Server:
        Timeout(i) =>
            \A k \in Server: currentTerm[k] <= currentTerm'[k]
    BY DEF ServerVarsTypeOK, Timeout

LEMMA TimeoutAppendEntriesMessagesShape ==
    \A i \in Server:
        Timeout(i) =>
            \A m:
                /\ m \in messages'
                /\ m.mtype \in {AppendEntriesRequest, AppendEntriesResponse}
                => m \in messages
<1>1. \A i \in Server: \A m:
        Timeout(i) /\ m \in messages' =>
            m \in messages \/ m \in RequestVoteRequests(i, currentTerm[i] + 1)
    BY DEF Timeout, WithMessages
<1>2. \A i \in Server:
        \A m \in RequestVoteRequests(i, currentTerm[i] + 1):
            m.mtype = RequestVoteRequest
    BY DEF RequestVoteRequests
<1>3. RequestVoteRequest \notin {AppendEntriesRequest, AppendEntriesResponse}
    OBVIOUS
<1> QED BY <1>1, <1>2, <1>3

LEMMA HandleAppendEntriesRequestOtherServerShape ==
    TypeOK => \A m \in messages, k \in Server:
        /\ m.mtype = AppendEntriesRequest
        /\ k # m.mdest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        => /\ currentTerm'[k] = currentTerm[k]
           /\ state'[k] = state[k]
           /\ log'[k] = log[k]
    BY MessageFieldsTypeOK
    DEF HandleAppendEntriesRequest, TypeOK, MsgTypeOK,
        ServerVarsTypeOK, LogVarsTypeOK

LEMMA SendInvariantNext ==
    /\ TypeOK
    /\ SendInvariant
    /\ [Next]_vars
    => SendInvariant'
BY MessageFieldsTypeOK
DEF Next, Restart, Timeout, BecomeLeader, ClientRequest,
    AdvanceCommitIndex, AppendEntries, LeaderStepDown, Receive, UpdateTerm,
    HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
    HandleAppendEntriesRequest, HandleAppendEntriesResponse,
    Send, WithMessage, WithMessages, RequestVoteRequests,
    AppendEntriesMessage, vars, TypeOK, MsgTypeOK, ServerVarsTypeOK,
    SendInvariant

LEMMA RequestIndexBoundNext ==
    /\ LogVarsTypeOK'
    /\ TypeOK
    /\ RequestIndexBound
    /\ NextIndexBound
    /\ SendInvariant
    /\ [Next]_vars
    => RequestIndexBound'
<1> USE DEF TypeOK, MsgTypeOK, ServerVarsTypeOK,
        SendInvariant, NextIndexBound, RequestIndexBound
<1>stutter. RequestIndexBound /\ TypeOK /\ UNCHANGED vars => RequestIndexBound'
    BY DEF vars
<1>restart. \A i \in Server:
        RequestIndexBound /\ TypeOK /\ Restart(i) => RequestIndexBound'
    BY MessageFieldsTypeOK DEF Restart
<1>timeout. \A i \in Server:
            /\ RequestIndexBound
            /\ TypeOK
            /\ SendInvariant
            /\ Timeout(i)
            => RequestIndexBound'
    BY TimeoutAppendEntriesMessagesShape, MessageFieldsTypeOK
    DEF Timeout
<1>leader. \A i \in Server:
        RequestIndexBound /\ TypeOK /\ BecomeLeader(i) => RequestIndexBound'
    BY MessageFieldsTypeOK DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        RequestIndexBound /\ TypeOK /\ LogVarsTypeOK' /\ ClientRequest(i, v) => RequestIndexBound'
    <2> SUFFICES ASSUME NEW i \in Server, NEW v \in Value, TypeOK, RequestIndexBound,
                        LogVarsTypeOK', ClientRequest(i, v)
                 PROVE RequestIndexBound'
        OBVIOUS
    <2>lengths. \A k \in Server: Len(log[k]) <= Len(log'[k])
        BY ClientRequestLogLengthsShape
    <2> SUFFICES ASSUME NEW m \in messages',
                          m.mtype = AppendEntriesRequest,
                          m.mterm = currentTerm'[m.msource],
                          state'[m.msource] \in {Candidate, Leader}
                 PROVE  m.mprevLogIndex + Len(m.mentries)
                        <= Len(log'[m.msource])
        BY DEF RequestIndexBound, ClientRequest
    <2>1. m \in messages /\ m.msource \in Server
        BY MessageFieldsTypeOK DEF TypeOK, MsgTypeOK, ClientRequest
    <2>2. m.mprevLogIndex + Len(m.mentries) <= Len(log[m.msource])
        BY <2>1 DEF RequestIndexBound, ClientRequest
    <2>3. Len(log[m.msource]) <= Len(log'[m.msource])
        BY <2>lengths, <2>1
    <2>4. /\ m.mprevLogIndex \in Nat
           /\ Len(m.mentries) \in Nat
           /\ Len(log[m.msource]) \in Nat
           /\ Len(log'[m.msource]) \in Nat
        BY <2>1, MessageFieldsTypeOK, LenProperties
        DEF TypeOK, MsgTypeOK, LogVarsTypeOK
    <2> QED BY <2>2, <2>3, <2>4, NatLeqTransitive
<1>commit. \A i \in Server:
        RequestIndexBound /\ TypeOK /\ AdvanceCommitIndex(i) => RequestIndexBound'
    BY DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        /\ NextIndexBound
        /\ RequestIndexBound
        /\ TypeOK
        /\ AppendEntries(i, j)
        => RequestIndexBound'
    BY AppendEntriesLastEntryTypeOK, SubSeqProperties, LenProperties
    DEF AppendEntries, Send, WithMessage, WithMessages, AppendEntriesMessage,
        AppendEntriesEntries, AppendEntriesLastEntry, NextIndexBound, TypeOK,
        LeaderVarsTypeOK, LogVarsTypeOK
<1>step_down. \A i \in Server:
        RequestIndexBound /\ TypeOK /\ LeaderStepDown(i) => RequestIndexBound'
    BY MessageFieldsTypeOK DEF LeaderStepDown
<1>receive. \A m \in messages:
        RequestIndexBound /\ TypeOK /\ Receive(m) => RequestIndexBound'
    <2>update_term. \A m \in messages:
            RequestIndexBound /\ TypeOK /\ UpdateTerm(m.mdest, m.msource, m) =>
                RequestIndexBound'
        BY MessageFieldsTypeOK DEF UpdateTerm
    <2>request_vote_request. \A m \in messages:
            /\ RequestIndexBound
            /\ TypeOK
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => RequestIndexBound'
        BY MessageFieldsTypeOK
        DEF HandleRequestVoteRequest, Send, WithMessage, WithMessages
    <2>request_vote_response. \A m \in messages:
            /\ RequestIndexBound
            /\ TypeOK
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => RequestIndexBound'
        BY DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ RequestIndexBound
            /\ TypeOK
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => RequestIndexBound'
        <3> SUFFICES ASSUME NEW m \in messages, 
                            RequestIndexBound, TypeOK,
                            m.mtype = AppendEntriesRequest,
                            HandleAppendEntriesRequest(m.mdest, m.msource, m),
                            NEW q \in messages',
                            q.mtype = AppendEntriesRequest,
                            q.mterm = currentTerm'[q.msource],
                            state'[q.msource] \in {Candidate, Leader}
                   PROVE  q.mprevLogIndex + Len(q.mentries)
                          <= Len(log'[q.msource])
            BY DEF RequestIndexBound
        <3>1. q \in messages /\ q.msource \in Server
            BY MessageFieldsTypeOK
            DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages,
                TypeOK, MsgTypeOK
        <3>same_server. CASE q.msource = m.mdest
            BY <3>same_server, <3>1, MessageFieldsTypeOK
            DEF HandleAppendEntriesRequest, TypeOK,
                MsgTypeOK, RequestIndexBound
        <3>other_server. CASE q.msource # m.mdest
            <4> USE <3>other_server, <3>1
            <4>1. /\ currentTerm'[q.msource] = currentTerm[q.msource]
                  /\ state'[q.msource] = state[q.msource]
                  /\ log'[q.msource] = log[q.msource]
                BY HandleAppendEntriesRequestOtherServerShape
            <4>2. q.mprevLogIndex + Len(q.mentries)
                    <= Len(log[q.msource])
                BY <3>1, <4>1 DEF RequestIndexBound
            <4> QED BY <4>1, <4>2
        <3> QED BY <3>same_server, <3>other_server
    <2>append_entries_response. \A m \in messages:
            /\ RequestIndexBound
            /\ TypeOK
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => RequestIndexBound'
        BY DEF HandleAppendEntriesResponse
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response DEF Receive, HandleMsg
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter
    DEF Next, vars

LEMMA ResponseTermBoundNext ==
    /\ TypeOK
    /\ ResponseTermBound
    /\ SendInvariant
    /\ [Next]_vars
    => ResponseTermBound'
<1> USE
    DEF TypeOK, MsgTypeOK, ServerVarsTypeOK,
        SendInvariant, ResponseTermBound
<1>frame. ResponseTermBound /\ UNCHANGED <<messages, currentTerm>> => ResponseTermBound'
    OBVIOUS
<1>timeout. \A i \in Server:
        ResponseTermBound /\ TypeOK /\ Timeout(i) => ResponseTermBound'
    BY TimeoutAppendEntriesMessagesShape, TimeoutCurrentTermShape,
        MessageFieldsTypeOK DEF Timeout
<1>append_entries. \A i, j \in Server:
        ResponseTermBound /\ TypeOK /\ AppendEntries(i, j) => ResponseTermBound'
    BY MessageFieldsTypeOK
    DEF AppendEntries, Send, WithMessage, WithMessages, AppendEntriesMessage
<1>receive. \A m \in messages:
        /\ ResponseTermBound
        /\ TypeOK
        /\ SendInvariant
        /\ Receive(m)
        => ResponseTermBound'
    BY MessageFieldsTypeOK
    DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesRequest,
        HandleAppendEntriesResponse, Send, WithMessage, WithMessages
<1> QED BY <1>frame, <1>timeout, <1>append_entries, <1>receive
    DEF Next, vars, Restart, BecomeLeader, ClientRequest, AdvanceCommitIndex, LeaderStepDown

LEMMA ResponseIndexBoundNext ==
    /\ LogVarsTypeOK'
    /\ TypeOK
    /\ RequestIndexBound
    /\ ResponseIndexBound
    /\ ResponseTermBound
    /\ [Next]_vars
    => ResponseIndexBound'
<1> USE
    DEF TypeOK, MsgTypeOK, ServerVarsTypeOK,
        RequestIndexBound, ResponseTermBound,
        ResponseIndexBound
<1>stutter. ResponseIndexBound /\ TypeOK /\ UNCHANGED vars => ResponseIndexBound'
    BY DEF vars
<1>restart. \A i \in Server:
        ResponseIndexBound /\ TypeOK /\ Restart(i) => ResponseIndexBound'
    BY MessageFieldsTypeOK DEF Restart
<1>timeout. \A i \in Server:
        ResponseTermBound /\ ResponseIndexBound /\ TypeOK /\ Timeout(i) => ResponseIndexBound'
    <2>same_server. ASSUME NEW i \in Server, NEW m \in messages,
                            ResponseTermBound, ResponseIndexBound, 
                            TypeOK, Timeout(i), m.mdest = i,
                            m.mtype = AppendEntriesResponse,
                            m.mterm = currentTerm'[m.mdest],
                            state'[m.mdest] \in {Candidate, Leader}
                    PROVE  m.mmatchIndex <= Len(log'[m.mdest])
        <3>zero. m.mmatchIndex = 0 =>
                m.mmatchIndex <= Len(log'[m.mdest])
            BY <2>same_server, MessageFieldsTypeOK, LenProperties
            DEF TypeOK, MsgTypeOK, LogVarsTypeOK, Timeout
        <3>positive. m.mmatchIndex > 0 => FALSE
            BY <2>same_server, TimeoutCurrentTermShape, MessageFieldsTypeOK
            DEF Timeout, TypeOK, MsgTypeOK, ResponseTermBound
        <3> QED BY <2>same_server, <3>zero, <3>positive, MessageFieldsTypeOK DEF TypeOK, MsgTypeOK
    <2>other_server. \A i \in Server, m \in messages:
            /\ ResponseIndexBound
            /\ TypeOK
            /\ Timeout(i)
            /\ m.mdest # i
            /\ m.mtype = AppendEntriesResponse
            /\ m.mterm = currentTerm'[m.mdest]
            /\ state'[m.mdest] \in {Candidate, Leader}
            => m.mmatchIndex <= Len(log'[m.mdest])
        BY MessageFieldsTypeOK
        DEF Timeout, TypeOK, MsgTypeOK, ResponseIndexBound
    <2> QED BY <2>same_server, <2>other_server,
        TimeoutAppendEntriesMessagesShape, MessageFieldsTypeOK
        DEF ResponseIndexBound
<1>leader. \A i \in Server:
        ResponseIndexBound /\ TypeOK /\ BecomeLeader(i) => ResponseIndexBound'
    BY MessageFieldsTypeOK DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        ResponseIndexBound /\ TypeOK /\ LogVarsTypeOK' /\ ClientRequest(i, v) => ResponseIndexBound'
    <2> SUFFICES ASSUME NEW i \in Server, NEW v \in Value, TypeOK, ResponseIndexBound,
                        LogVarsTypeOK', ClientRequest(i, v)
                 PROVE ResponseIndexBound'
        OBVIOUS
    <2>lengths. \A k \in Server: Len(log[k]) <= Len(log'[k])
        BY ClientRequestLogLengthsShape
    <2> SUFFICES ASSUME NEW m \in messages',
                          m.mtype = AppendEntriesResponse,
                          m.mterm = currentTerm'[m.mdest],
                          state'[m.mdest] \in {Candidate, Leader}
                 PROVE  m.mmatchIndex <= Len(log'[m.mdest])
        BY DEF ResponseIndexBound, ClientRequest
    <2>1. m \in messages /\ m.mdest \in Server
        BY MessageFieldsTypeOK DEF TypeOK, MsgTypeOK, ClientRequest
    <2>2. m.mmatchIndex <= Len(log[m.mdest])
        BY <2>1 DEF ResponseIndexBound, ClientRequest
    <2>3. Len(log[m.mdest]) <= Len(log'[m.mdest])
        BY <2>lengths, <2>1
    <2>4. /\ m.mmatchIndex \in Nat
           /\ Len(log[m.mdest]) \in Nat
           /\ Len(log'[m.mdest]) \in Nat
        BY <2>1, MessageFieldsTypeOK, LenProperties
        DEF TypeOK, MsgTypeOK, LogVarsTypeOK
    <2> QED BY <2>2, <2>3, <2>4, NatLeqTransitive
<1>commit. \A i \in Server:
        ResponseIndexBound /\ TypeOK /\ AdvanceCommitIndex(i) => ResponseIndexBound'
    BY DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        ResponseIndexBound /\ TypeOK /\ AppendEntries(i, j) => ResponseIndexBound'
    BY MessageFieldsTypeOK
    DEF AppendEntries, Send, WithMessage, WithMessages, AppendEntriesMessage
<1>step_down. \A i \in Server:
        ResponseIndexBound /\ TypeOK /\ LeaderStepDown(i) => ResponseIndexBound'
    BY MessageFieldsTypeOK DEF LeaderStepDown
<1>receive. \A m \in messages:
        RequestIndexBound /\ ResponseIndexBound /\ TypeOK /\ Receive(m) => ResponseIndexBound'
    <2>update_term. \A m \in messages:
            ResponseIndexBound /\ TypeOK /\ UpdateTerm(m.mdest, m.msource, m) =>
                ResponseIndexBound'
        BY MessageFieldsTypeOK DEF UpdateTerm
    <2>request_vote_request. \A m \in messages:
            /\ ResponseIndexBound
            /\ TypeOK
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => ResponseIndexBound'
        BY MessageFieldsTypeOK
        DEF HandleRequestVoteRequest, Send, WithMessage, WithMessages
    <2>request_vote_response. \A m \in messages:
            /\ ResponseIndexBound
            /\ TypeOK
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => ResponseIndexBound'
        BY DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ RequestIndexBound
            /\ ResponseIndexBound
            /\ TypeOK
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => ResponseIndexBound'
        <3> SUFFICES ASSUME NEW m \in messages, 
                            RequestIndexBound, ResponseIndexBound, TypeOK,
                            m.mtype = AppendEntriesRequest,
                            HandleAppendEntriesRequest(m.mdest, m.msource, m),
                            NEW q \in messages',
                            q.mtype = AppendEntriesResponse,
                            q.mterm = currentTerm'[q.mdest],
                            state'[q.mdest] \in {Candidate, Leader}
                   PROVE  q.mmatchIndex <= Len(log'[q.mdest])
            BY DEF ResponseIndexBound
        <3>old_response. CASE q \in messages
            <4> USE <3>old_response
            <4>same_server. CASE q.mdest = m.mdest
                BY <4>same_server, MessageFieldsTypeOK
                DEF HandleAppendEntriesRequest, TypeOK, MsgTypeOK, ResponseIndexBound,
                    LogVarsTypeOK, ServerVarsTypeOK
            <4>other_server. CASE q.mdest # m.mdest
                BY <4>other_server, HandleAppendEntriesRequestOtherServerShape, MessageFieldsTypeOK
                DEF TypeOK, MsgTypeOK, ResponseIndexBound
            <4> QED BY <4>same_server, <4>other_server
        <3>new_response. CASE q \notin messages
            <4> USE <3>new_response
            <4>location. /\ q.mdest = m.msource
                         /\ currentTerm'[q.mdest] = currentTerm[q.mdest]
                         /\ state'[q.mdest] = state[q.mdest]
                         /\ log'[q.mdest] = log[q.mdest]
                BY HandleAppendEntriesRequestOtherServerShape,
                    MessageFieldsTypeOK
                DEF HandleAppendEntriesRequest, Send, WithMessage,
                    WithMessages, TypeOK, MsgTypeOK
            <4>zero. q.mmatchIndex = 0 =>
                    q.mmatchIndex <= Len(log'[q.mdest])
                BY <4>location, MessageFieldsTypeOK, LenProperties
                DEF TypeOK, MsgTypeOK, LogVarsTypeOK
            <4>positive. q.mmatchIndex > 0 =>
                    q.mmatchIndex <= Len(log'[q.mdest])
                BY <4>location, MessageFieldsTypeOK, LenProperties
                DEF HandleAppendEntriesRequest, Send, WithMessage,
                    WithMessages, TypeOK, MsgTypeOK,
                    RequestIndexBound
            <4>cases. q.mmatchIndex = 0 \/ q.mmatchIndex > 0
                BY MessageFieldsTypeOK
                DEF HandleAppendEntriesRequest, Send, WithMessage,
                    WithMessages, TypeOK, MsgTypeOK
            <4> QED BY <4>zero, <4>positive, <4>cases
        <3> QED BY <3>old_response, <3>new_response
    <2>append_entries_response. \A m \in messages:
            /\ ResponseIndexBound
            /\ TypeOK
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => ResponseIndexBound'
        BY DEF HandleAppendEntriesResponse
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response DEF Receive, HandleMsg
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter
        DEF Next, vars

LEMMA NextIndexBoundNext ==
    /\ LogVarsTypeOK'
    /\ TypeOK
    /\ NextIndexBound
    /\ MatchIndexBelowNextIndex
    /\ ResponseIndexBound
    /\ [Next]_vars
    => NextIndexBound'
<1> USE
    DEF TypeOK, MsgTypeOK, ServerVarsTypeOK,
        LeaderVarsTypeOK, LogVarsTypeOK, ResponseIndexBound, NextIndexBound
<1>stutter. NextIndexBound /\ TypeOK /\ UNCHANGED vars => NextIndexBound'
    BY DEF vars
<1>restart. \A i \in Server:
        NextIndexBound /\ TypeOK /\ Restart(i) => NextIndexBound'
    BY LenProperties DEF Restart
<1>timeout. \A i \in Server:
        NextIndexBound /\ TypeOK /\ Timeout(i) => NextIndexBound'
    BY LenProperties
    DEF Timeout, NextIndexBound
<1>leader. \A i \in Server:
        NextIndexBound /\ TypeOK /\ BecomeLeader(i) => NextIndexBound'
    <2> SUFFICES ASSUME NEW i \in Server, NextIndexBound, TypeOK,
                        BecomeLeader(i), NEW server \in Server, NEW peer \in Server,
                        state'[server] = Leader
                 PROVE /\ nextIndex'[server][peer] <= Len(log'[server]) + 1
                       /\ matchIndex'[server][peer] <= Len(log'[server])
        BY DEF NextIndexBound
    <2>shape. /\ nextIndex' = [nextIndex EXCEPT
                                 ![i] = [j \in Server |-> Len(log[i]) + 1]]
               /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
               /\ state' = [state EXCEPT ![i] = Leader]
               /\ UNCHANGED log
        BY DEF BecomeLeader
    <2>length. Len(log[i]) \in Nat
        BY LenProperties
    <2>same. CASE server = i
        BY ONLY <2>shape, <2>length, <2>same, i \in Server, peer \in Server,
                nextIndex \in [Server -> [Server -> Nat \ {0}]],
                matchIndex \in [Server -> [Server -> Nat]], SMT
    <2>other. CASE server # i
        <3>bound. /\ nextIndex[server][peer] <= Len(log[server]) + 1
                   /\ matchIndex[server][peer] <= Len(log[server])
            BY <2>shape, <2>other, NextIndexBound
        <3> QED BY ONLY <2>shape, <2>other, <3>bound,
                server \in Server, peer \in Server, i \in Server,
                nextIndex \in [Server -> [Server -> Nat \ {0}]],
                matchIndex \in [Server -> [Server -> Nat]], SMT
    <2> QED BY <2>same, <2>other
<1>client_request. \A i \in Server, v \in Value:
        NextIndexBound /\ TypeOK /\ LogVarsTypeOK' /\ ClientRequest(i, v) => NextIndexBound'
    <2> SUFFICES ASSUME NEW i \in Server, NEW v \in Value, TypeOK, NextIndexBound,
                        LogVarsTypeOK', ClientRequest(i, v)
                 PROVE NextIndexBound'
        OBVIOUS
    <2>lengths. \A k \in Server: Len(log[k]) <= Len(log'[k])
        BY ClientRequestLogLengthsShape
    <2> SUFFICES ASSUME NEW server \in Server, NEW j \in Server,
                          state'[server] = Leader
                 PROVE  /\ nextIndex'[server][j] <= Len(log'[server]) + 1
                        /\ matchIndex'[server][j] <= Len(log'[server])
        BY DEF NextIndexBound, ClientRequest
    <2>1. /\ nextIndex[server][j] <= Len(log[server]) + 1
           /\ matchIndex[server][j] <= Len(log[server])
        BY DEF NextIndexBound, ClientRequest
    <2>2. Len(log[server]) <= Len(log'[server])
        BY <2>lengths, SMT
    <2>3. /\ nextIndex[server][j] \in Nat
           /\ matchIndex[server][j] \in Nat
           /\ Len(log[server]) \in Nat
           /\ Len(log'[server]) \in Nat
        BY LenProperties
        DEF TypeOK, LeaderVarsTypeOK, LogVarsTypeOK
    <2> QED BY <2>1, <2>2, <2>3, NatLeqTransitive DEF ClientRequest
<1>commit. \A i \in Server:
        NextIndexBound /\ TypeOK /\ AdvanceCommitIndex(i) => NextIndexBound'
    BY DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        NextIndexBound /\ TypeOK /\ AppendEntries(i, j) => NextIndexBound'
    BY DEF AppendEntries
<1>step_down. \A i \in Server:
        NextIndexBound /\ TypeOK /\ LeaderStepDown(i) => NextIndexBound'
    BY DEF LeaderStepDown
<1>receive. \A m \in messages:
        MatchIndexBelowNextIndex /\ ResponseIndexBound /\ NextIndexBound
            /\ TypeOK /\ Receive(m) => NextIndexBound'
    <2>update_term. \A m \in messages:
            NextIndexBound /\ TypeOK /\ UpdateTerm(m.mdest, m.msource, m) =>
                NextIndexBound'
        BY MessageFieldsTypeOK DEF UpdateTerm
    <2>request_vote_request. \A m \in messages:
            /\ NextIndexBound
            /\ TypeOK
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => NextIndexBound'
        BY DEF HandleRequestVoteRequest
    <2>request_vote_response. \A m \in messages:
            /\ NextIndexBound
            /\ TypeOK
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => NextIndexBound'
        BY DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ NextIndexBound
            /\ TypeOK
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => NextIndexBound'
        BY MessageFieldsTypeOK DEF HandleAppendEntriesRequest
    <2>append_entries_response. \A m \in messages:
            /\ MatchIndexBelowNextIndex

            /\ ResponseIndexBound
            /\ NextIndexBound
            /\ TypeOK
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => NextIndexBound'
        <3> SUFFICES ASSUME NEW m \in messages,
                            MatchIndexBelowNextIndex,
                            ResponseIndexBound,
                            NextIndexBound,
                            TypeOK,
                            m.mtype = AppendEntriesResponse,
                            HandleAppendEntriesResponse(
                                m.mdest, m.msource, m),
                            NEW i \in Server, NEW j \in Server,
                            state'[i] = Leader
                   PROVE  /\ nextIndex'[i][j] <= Len(log'[i]) + 1
                          /\ matchIndex'[i][j] <= Len(log'[i])
            BY DEF NextIndexBound
        <3>fields. /\ m.mdest \in Server /\ m.msource \in Server
                    /\ m.mmatchIndex \in Nat
            BY MessageFieldsTypeOK DEF TypeOK, MsgTypeOK
        <3>old_bound. /\ nextIndex[i][j] <= Len(log[i]) + 1
                       /\ matchIndex[i][j] <= Len(log[i])
            BY NextIndexBound DEF HandleAppendEntriesResponse
        <3>response_bound. m.mmatchIndex <= Len(log[m.mdest])
            BY <3>fields, ResponseIndexBound DEF HandleAppendEntriesResponse
        <3>frame. UNCHANGED <<log, state>>
            BY DEF HandleAppendEntriesResponse
        <3>changed_server. CASE i = m.mdest
            <4>success. CASE m.msuccess
                <5>shape. \/ UNCHANGED <<nextIndex, matchIndex>>
                           \/ /\ nextIndex' = [nextIndex EXCEPT
                                                  ![m.mdest][m.msource] = m.mmatchIndex + 1]
                              /\ matchIndex' = [matchIndex EXCEPT
                                                   ![m.mdest][m.msource] = m.mmatchIndex]
                    BY <4>success DEF HandleAppendEntriesResponse
                <5>entries.
                    \/ /\ nextIndex'[i][j] = nextIndex[i][j]
                       /\ matchIndex'[i][j] = matchIndex[i][j]
                    \/ /\ nextIndex'[i][j] = m.mmatchIndex + 1
                       /\ matchIndex'[i][j] = m.mmatchIndex
                    BY ONLY <5>shape, <3>fields, <3>changed_server,
                            i \in Server, j \in Server,
                            nextIndex \in [Server -> [Server -> Nat \ {0}]],
                            matchIndex \in [Server -> [Server -> Nat]], SMT
                <5>length. Len(log[i]) \in Nat
                    BY LenProperties
                <5> QED BY ONLY <5>entries, <5>length, <3>old_bound,
                        <3>response_bound, <3>frame, <3>changed_server,
                        <3>fields, SMT
            <4>failure. CASE ~m.msuccess
                <5>same_source. CASE j = m.msource
                    <6>log. log'[i] = log[i]
                        BY <3>changed_server, <4>failure
                        DEF HandleAppendEntriesResponse
                    <6>update. /\ nextIndex'[i][j] =
                                Max({nextIndex[i][j] - 1,
                                    matchIndex[i][j] + 1})
                               /\ UNCHANGED matchIndex
                        BY <3>changed_server, <4>failure,
                            <5>same_source
                        DEF HandleAppendEntriesResponse
                    <6>bound. /\ Max({nextIndex[i][j] - 1, matchIndex[i][j] + 1}) <= Len(log[i]) + 1
                              /\ matchIndex[i][j] <= Len(log[i])
                        <7>leader. state[i] = Leader
                            BY DEF HandleAppendEntriesResponse
                        <7>next_bound. nextIndex[i][j]
                                <= Len(log[i]) + 1
                            BY <7>leader, NextIndexBound
                        <7>match_less. matchIndex[i][j]
                                < nextIndex[i][j]
                            BY SMTT(30) DEF MatchIndexBelowNextIndex
                        <7>match_bound. matchIndex[i][j] + 1
                                <= Len(log[i]) + 1
                            BY <7>match_less, <7>next_bound,
                                NatLtLeqPlusOne, SMT
                            DEF TypeOK, LeaderVarsTypeOK, LogVarsTypeOK
                        <7>types. /\ nextIndex[i][j] \in Nat
                                   /\ Len(log[i]) \in Nat
                                   /\ nextIndex[i][j] - 1 \in Nat
                                   /\ matchIndex[i][j] + 1 \in Nat
                                   /\ Len(log[i]) + 1 \in Nat
                            BY LenProperties, SMT
                        <7>old_match. matchIndex[i][j] <= Len(log[i])
                            BY <7>leader, NextIndexBound
                        <7> QED BY ONLY <7>next_bound, <7>match_bound,
                            <7>old_match, <7>types, MaxUpperBound, SMT
                    <6> QED BY <6>log, <6>update, <6>bound
                <5>other_source. CASE j # m.msource
                    BY <3>changed_server, <4>failure, <5>other_source,
                        NextIndexBound, LenProperties
                    DEF HandleAppendEntriesResponse, NextIndexBound
                <5> QED BY <5>same_source, <5>other_source
            <4> QED BY <3>changed_server, <4>success, <4>failure
        <3>other_server. CASE i # m.mdest
            <4>indexes. /\ nextIndex'[i][j] = nextIndex[i][j]
                         /\ matchIndex'[i][j] = matchIndex[i][j]
                BY ONLY <3>other_server, <3>fields, i \in Server, j \in Server,
                        nextIndex \in [Server -> [Server -> Nat \ {0}]],
                        matchIndex \in [Server -> [Server -> Nat]],
                        HandleAppendEntriesResponse(m.mdest, m.msource, m), SMT
                    DEF HandleAppendEntriesResponse
            <4> QED BY ONLY <4>indexes, <3>frame, <3>old_bound
        <3> QED BY <3>changed_server, <3>other_server
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response DEF Receive, HandleMsg
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter
    DEF Next, vars

LEMMA MessagesMonotonicNext ==
    [Next]_vars => MessagesMonotonic
BY DEF MessagesMonotonic, Next, Restart, Timeout, BecomeLeader, ClientRequest,
    AdvanceCommitIndex, AppendEntries, LeaderStepDown, Receive, UpdateTerm,
    HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
    HandleAppendEntriesRequest, HandleAppendEntriesResponse,
    Send, WithMessage, WithMessages, vars

LEMMA NextWonMonotonicShape ==
    [Next]_vars =>
        \A candidate, term:
            Won(candidate, term) => Won(candidate, term)'
    BY MessagesMonotonicNext DEF MessagesMonotonic, Won, Started, VoteFor, Grant

LEMMA UnchangedVotesPreserveVoteInvariants ==
    /\ VoteCurrentInv
    /\ VoteForUniqueInv
    /\ UNCHANGED <<messages, currentTerm, votedFor>>
    => VoteCurrentInv' /\ VoteForUniqueInv'
    BY DEF VoteCurrentInv, VoteForUniqueInv, VoteFor, Grant, Started

LEMMA VoteInvariantsNext ==
    /\ TypeOK
    /\ SendInvariant
    /\ VoteCurrentInv
    /\ VoteForUniqueInv
    /\ [Next]_vars
    => VoteCurrentInv' /\ VoteForUniqueInv'
<1> SUFFICES ASSUME TypeOK, SendInvariant, VoteCurrentInv, VoteForUniqueInv, [Next]_vars
             PROVE VoteCurrentInv' /\ VoteForUniqueInv'
    OBVIOUS
<1> USE MessageFieldsTypeOK
    DEF TypeOK, MsgTypeOK,
        ServerVarsTypeOK, VoteCurrentInv, VoteForUniqueInv,
        SendInvariant
<1>bound. \A voter, candidate \in Server, term \in Nat:
        Server # {voter} /\ VoteFor(voter, candidate, term) =>
            term <= currentTerm[voter]
    BY DEF SendInvariant, VoteFor, Grant, Started
<1>stutter. UNCHANGED vars => VoteCurrentInv' /\ VoteForUniqueInv'
    BY Isa DEF vars, VoteFor, Grant, Started
<1>restart. \A i \in Server:
        Restart(i) => VoteCurrentInv' /\ VoteForUniqueInv'
    BY UnchangedVotesPreserveVoteInvariants, Zenon DEF Restart
<1>timeout. \A i \in Server:
        Timeout(i) => VoteCurrentInv' /\ VoteForUniqueInv'
    <2> SUFFICES ASSUME NEW i \in Server, Timeout(i)
                 PROVE VoteCurrentInv' /\ VoteForUniqueInv'
        OBVIOUS
    <2>votes. \A voter, candidate \in Server, term \in Nat:
        VoteFor(voter, candidate, term)' =>
            \/ VoteFor(voter, candidate, term)
            \/ /\ voter = i
               /\ candidate = i
               /\ term = currentTerm[i] + 1
        BY SMT DEF Timeout, WithMessages, RequestVoteRequests, VoteFor, Grant, Started
    <2>record. /\ currentTerm[i] \in Nat
               /\ currentTerm'[i] = currentTerm[i] + 1
               /\ votedFor'[i] = i
               /\ \A voter \in Server \ {i}:
                    /\ currentTerm'[voter] = currentTerm[voter]
                    /\ votedFor'[voter] = votedFor[voter]
        BY DEF Timeout, ServerVarsTypeOK
    <2>current. VoteCurrentInv'
        <3> SUFFICES ASSUME NEW voter \in Server,
                              NEW candidate \in Server, NEW term \in Nat,
                              Server # {voter}, VoteFor(voter, candidate, term)',
                              currentTerm'[voter] = term
                     PROVE  votedFor'[voter] = candidate
            BY DEF VoteCurrentInv
        <3>changed. CASE voter = i
            BY <3>changed, <2>votes, <2>record, <1>bound, SMT
        <3>other. CASE voter # i
            BY <3>other, <2>votes, <2>record, SMT
            DEF VoteCurrentInv
        <3> QED BY <3>changed, <3>other
    <2>unique. VoteForUniqueInv'
        <3>singleton. CASE Server = {i}
            BY <3>singleton DEF VoteForUniqueInv
        <3>multiple. CASE Server # {i}
            BY ONLY VoteCurrentInv, VoteForUniqueInv, <3>multiple, <2>votes, <2>record, <1>bound, SMT
            DEF VoteCurrentInv, VoteForUniqueInv
        <3> QED BY <3>singleton, <3>multiple
    <2> QED BY <2>current, <2>unique
<1>leader. \A i \in Server:
        BecomeLeader(i) => VoteCurrentInv' /\ VoteForUniqueInv'
    BY UnchangedVotesPreserveVoteInvariants, Zenon DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        ClientRequest(i, v) => VoteCurrentInv' /\ VoteForUniqueInv'
    BY UnchangedVotesPreserveVoteInvariants DEF ClientRequest
<1>commit. \A i \in Server:
        AdvanceCommitIndex(i) => VoteCurrentInv' /\ VoteForUniqueInv'
    BY UnchangedVotesPreserveVoteInvariants DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        AppendEntries(i, j) => VoteCurrentInv' /\ VoteForUniqueInv'
    <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server,
                          AppendEntries(i, j)
                 PROVE VoteCurrentInv' /\ VoteForUniqueInv'
        OBVIOUS
    <2>votes. \A voter, candidate, term:
        VoteFor(voter, candidate, term)' <=> VoteFor(voter, candidate, term)
        BY SMT
        DEF AppendEntries, Send, WithMessage, WithMessages, AppendEntriesMessage,
            VoteFor, Grant, Started
    <2>local. UNCHANGED <<currentTerm, votedFor>> BY DEF AppendEntries
    <2> QED BY ONLY VoteCurrentInv, VoteForUniqueInv, <2>votes, <2>local, SMT
        DEF VoteCurrentInv, VoteForUniqueInv
<1>step_down. \A i \in Server:
        LeaderStepDown(i) => VoteCurrentInv' /\ VoteForUniqueInv'
    BY UnchangedVotesPreserveVoteInvariants, Zenon DEF LeaderStepDown
<1>receive. \A m \in messages:
        Receive(m) => VoteCurrentInv' /\ VoteForUniqueInv'
    <2>update_term. \A m \in messages:
            UpdateTerm(m.mdest, m.msource, m) =>
                VoteCurrentInv' /\ VoteForUniqueInv'
        <3> SUFFICES ASSUME NEW m \in messages,
                             UpdateTerm(m.mdest, m.msource, m)
                    PROVE VoteCurrentInv' /\ VoteForUniqueInv'
            BY Zenon
        <3>votes. \A voter, candidate, term:
            VoteFor(voter, candidate, term)' <=> VoteFor(voter, candidate, term)
            BY DEF UpdateTerm, VoteFor, Grant, Started
        <3>record. /\ currentTerm'[m.mdest] > currentTerm[m.mdest]
                   /\ \A voter \in Server \ {m.mdest}:
                        /\ currentTerm'[voter] = currentTerm[voter]
                        /\ votedFor'[voter] = votedFor[voter]
            BY DEF UpdateTerm
        <3>current. VoteCurrentInv'
            <4> SUFFICES ASSUME NEW voter \in Server,
                                 NEW candidate \in Server, NEW term \in Nat,
                                 Server # {voter}, VoteFor(voter, candidate, term)',
                                 currentTerm'[voter] = term
                        PROVE votedFor'[voter] = candidate
                BY DEF VoteCurrentInv
            <4>vote. VoteFor(voter, candidate, term) BY <3>votes
            <4>changed. CASE voter = m.mdest
                BY <4>changed, <3>record, <4>vote, <1>bound, SMT
            <4>other. CASE voter # m.mdest
                BY <4>other, <3>record, <4>vote
                DEF VoteCurrentInv
            <4> QED BY <4>changed, <4>other
        <3> QED BY ONLY VoteCurrentInv, VoteForUniqueInv, <3>votes, <3>current, SMT
            DEF VoteCurrentInv, VoteForUniqueInv
    <2>request_vote_request. \A m \in messages:
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => VoteCurrentInv' /\ VoteForUniqueInv'
        <3> SUFFICES ASSUME NEW m \in messages, m.mtype = RequestVoteRequest,
                            HandleRequestVoteRequest(m.mdest, m.msource, m)
                     PROVE VoteCurrentInv' /\ VoteForUniqueInv'
            OBVIOUS
        <3>multiple. Server # {m.mdest}
            BY MessageFieldsTypeOK DEF SendInvariant
        <3>record. /\ UNCHANGED currentTerm
                   /\ \A voter \in Server:
                        votedFor[voter] \in Server => votedFor'[voter] = votedFor[voter]
            BY DEF HandleRequestVoteRequest, VoteGrant
        <3>votes. \A voter, candidate \in Server, term \in Nat:
            VoteFor(voter, candidate, term)' =>
                \/ VoteFor(voter, candidate, term)
                \/ /\ voter = m.mdest
                   /\ term = currentTerm'[voter]
                   /\ votedFor'[voter] = candidate
            BY SMT DEF HandleRequestVoteRequest, Send, WithMessage, WithMessages,
                VoteFor, Grant, Started
        <3>current. VoteCurrentInv'
            BY ONLY VoteCurrentInv, VoteForUniqueInv, <3>record, <3>votes, SMT
            DEF VoteCurrentInv
        <3>unique. VoteForUniqueInv'
            BY ONLY VoteCurrentInv, VoteForUniqueInv, <3>votes, <3>multiple, <3>current, SMT
            DEF VoteCurrentInv, VoteForUniqueInv
        <3> QED BY <3>current, <3>unique
    <2>request_vote_response. \A m \in messages:
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => VoteCurrentInv' /\ VoteForUniqueInv'
        BY UnchangedVotesPreserveVoteInvariants, Zenon
        DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => VoteCurrentInv' /\ VoteForUniqueInv'
        <3> SUFFICES ASSUME NEW m \in messages, m.mtype = AppendEntriesRequest,
                            HandleAppendEntriesRequest(m.mdest, m.msource, m)
                     PROVE VoteCurrentInv' /\ VoteForUniqueInv'
            OBVIOUS
        <3>votes. \A voter, candidate, term:
            VoteFor(voter, candidate, term)' <=> VoteFor(voter, candidate, term)
            BY SMT
            DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages,
                VoteFor, Grant, Started
        <3>local. UNCHANGED <<currentTerm, votedFor>> BY DEF HandleAppendEntriesRequest
        <3> QED BY ONLY VoteCurrentInv, VoteForUniqueInv, <3>votes, <3>local, SMT
            DEF VoteCurrentInv, VoteForUniqueInv
    <2>append_entries_response. \A m \in messages:
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => VoteCurrentInv' /\ VoteForUniqueInv'
        BY UnchangedVotesPreserveVoteInvariants, Zenon
        DEF HandleAppendEntriesResponse
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response DEF Receive, HandleMsg
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter, Zenon
        DEF Next, vars

LEMMA ActiveVotesInvNext ==
    /\ TypeOK
    /\ VoteCurrentInv
    /\ VoteForUniqueInv
    /\ ActiveVotesInv
    /\ [Next]_vars
    => ActiveVotesInv'
<1> SUFFICES ASSUME TypeOK, VoteCurrentInv, VoteForUniqueInv, ActiveVotesInv, [Next]_vars
             PROVE ActiveVotesInv'
    OBVIOUS
<1> USE MessageFieldsTypeOK
    DEF TypeOK, MsgTypeOK,
        ServerVarsTypeOK, CandidateVarsTypeOK, VoteCurrentInv, VoteForUniqueInv,
        ActiveVotesInv, Started, VoteFor, Grant
<1>stutter. UNCHANGED vars => ActiveVotesInv'
    BY DEF vars
<1>restart. \A i \in Server:
        Restart(i) => ActiveVotesInv'
    BY DEF Restart
<1>timeout. \A i \in Server:
        Timeout(i) => ActiveVotesInv'
    <2> SUFFICES ASSUME NEW i \in Server, Timeout(i),
                         NEW candidate \in Server,
                         state'[candidate] \in {Candidate, Leader}
                PROVE \A voter \in votesGranted'[candidate]:
                    VoteFor(voter, candidate, currentTerm[candidate])'
        BY DEF ActiveVotesInv
    <2>changed_server. CASE candidate = i
        <3> USE <2>changed_server
        <3>1. \/ Server = {candidate}
                \/ \E m \in messages':
                    /\ m.mtype = RequestVoteRequest
                    /\ m.mterm = currentTerm'[candidate]
                    /\ m.msource = candidate
            <4>singleton. CASE Server = {candidate}
                BY <4>singleton
            <4>multiple. CASE Server # {candidate}
                <5> USE <4>multiple
                <5>1. Server \ {candidate} # {} OBVIOUS
                <5>2. PICK j \in Server \ {candidate} : TRUE BY <5>1
                <5>3. [mtype |-> RequestVoteRequest,
                        mterm |-> currentTerm[candidate] + 1,
                        mlastLogTerm |-> LastTerm(log[candidate]),
                        mlastLogIndex |-> Len(log[candidate]),
                        msource |-> candidate,
                        mdest |-> j] \in messages'
                    BY DEF Timeout, WithMessages, RequestVoteRequests
                <5>4. currentTerm'[candidate] = currentTerm[candidate] + 1
                    BY DEF Timeout, TypeOK, ServerVarsTypeOK
                <5>5. \E m \in messages':
                            /\ m.mtype = RequestVoteRequest
                            /\ m.mterm = currentTerm'[candidate]
                            /\ m.msource = candidate
                    BY <5>3, <5>4
                <5> QED BY <5>5
            <4> QED BY <4>singleton, <4>multiple
        <3>2. \A voter \in votesGranted'[candidate]: voter = candidate
            BY DEF Timeout
        <3> QED BY <3>1, <3>2 DEF VoteFor, Started
    <2>other_server. CASE candidate # i
        <3> USE <2>other_server
        <3>1. messages \subseteq messages'
            BY DEF Timeout, WithMessages
        <3>2. /\ currentTerm'[candidate] = currentTerm[candidate]
              /\ state'[candidate] = state[candidate]
              /\ votesGranted'[candidate] = votesGranted[candidate]
            BY DEF Timeout
        <3> QED BY <3>1, <3>2
            DEF ActiveVotesInv, Started, VoteFor, Grant
    <2> QED BY <2>changed_server, <2>other_server
<1>leader. \A i \in Server:
        BecomeLeader(i) => ActiveVotesInv'
    BY DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        ClientRequest(i, v) => ActiveVotesInv'
    BY DEF ClientRequest
<1>commit. \A i \in Server:
        AdvanceCommitIndex(i) => ActiveVotesInv'
    BY DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        AppendEntries(i, j) => ActiveVotesInv'
    BY DEF AppendEntries, Send, WithMessage, WithMessages,
        AppendEntriesMessage
<1>step_down. \A i \in Server:
        LeaderStepDown(i) => ActiveVotesInv'
    BY DEF LeaderStepDown
<1>receive. \A m \in messages:
        Receive(m) => ActiveVotesInv'
    BY DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesRequest,
        HandleAppendEntriesResponse, Send, WithMessage, WithMessages
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter
        DEF Next, vars

LEMMA LeaderQuorumInvNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ CandidateVarsTypeOK
    /\ LeaderQuorumInv
    /\ [Next]_vars
    => LeaderQuorumInv'
    BY MessageFieldsTypeOK, SMTT(30)
    DEF Next, vars, Restart, Timeout, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, AppendEntries, LeaderStepDown, Receive, UpdateTerm,
        HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse,
        MsgTypeOK, ServerVarsTypeOK,
        CandidateVarsTypeOK, LeaderQuorumInv

LEMMA ActiveVotesAndLeaderQuorumImpliesActiveLeaderWon ==
    /\ ActiveVotesInv
    /\ LeaderQuorumInv
    => ActiveLeaderWonInv
    BY DEF ActiveVotesInv, LeaderQuorumInv, ActiveLeaderWonInv, Won

LEMMA TermOwnerStable ==
    \A owner \in Server: \A term, index:
        /\ TermOwner(owner, term, index)
        /\ Won(owner, term)'
        /\ currentTerm'[owner] = currentTerm[owner]
        /\ state'[owner] = state[owner]
        /\ log'[owner] = log[owner]
        => TermOwner(owner, term, index)'
    BY DEF TermOwner, OwnerActive, LogHasTermAt

LEMMA TermOwnerMonotonicNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK /\ ServerVarsTypeOK'
    /\ [Next]_vars
    => TermOwnerMonotonic
<1> SUFFICES ASSUME ServerVarsTypeOK, LogVarsTypeOK, MsgTypeOK,
                    [Next]_vars, ServerVarsTypeOK',
                    NEW owner \in Server, NEW term \in Nat, NEW index \in Nat,
                    TermOwner(owner, term, index)
             PROVE TermOwner(owner, term, index)'
    BY DEF TermOwnerMonotonic
<1> USE NextWonMonotonicShape, AppendProperties, LenProperties
    DEF ServerVarsTypeOK,
        LogVarsTypeOK,
        TermOwner, OwnerActive, LogHasTermAt
<1>stutter. UNCHANGED vars /\
        TermOwner(owner, term, index) => TermOwner(owner, term, index)'
    BY DEF vars
<1>restart. \A i \in Server:
        Restart(i) /\ TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    <2> SUFFICES ASSUME NEW i \in Server, Restart(i),
                         TermOwner(owner, term, index)
                PROVE  TermOwner(owner, term, index)'
        OBVIOUS
    <2>changed_server. CASE owner = i
        <3> USE <2>changed_server
        <3>1. Won(owner, term)' BY NextWonMonotonicShape
        <3>2. /\ term <= currentTerm'[owner]
              /\ ~OwnerActive(owner, term)'
            BY DEF Restart, TermOwner, OwnerActive
        <3> QED BY <3>1, <3>2 DEF TermOwner
    <2>other_server. CASE owner # i
        <3> USE <2>other_server
        <3>1. Won(owner, term)' BY NextWonMonotonicShape
        <3>2. /\ currentTerm'[owner] = currentTerm[owner]
              /\ state'[owner] = state[owner]
              /\ log'[owner] = log[owner]
            BY DEF Restart
        <3> QED BY <3>1, <3>2, TermOwnerStable
    <2> QED BY <2>changed_server, <2>other_server
<1>timeout. \A i \in Server:
        Timeout(i) /\ TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    <2> SUFFICES ASSUME NEW i \in Server, Timeout(i),
                         TermOwner(owner, term, index)
                PROVE  TermOwner(owner, term, index)'
        OBVIOUS
    <2>changed_server. CASE owner = i
        BY <2>changed_server, NextWonMonotonicShape
        DEF Timeout, TermOwner, OwnerActive
    <2>other_server. CASE owner # i
        BY <2>other_server, TermOwnerStable, NextWonMonotonicShape DEF Timeout
    <2> QED BY <2>changed_server, <2>other_server
<1>leader. \A i \in Server:
        BecomeLeader(i) /\
            TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    <2> SUFFICES ASSUME NEW i \in Server, 
                         BecomeLeader(i), TermOwner(owner, term, index)
                PROVE  TermOwner(owner, term, index)'
        OBVIOUS
    <2>changed_server. CASE owner = i
        BY <2>changed_server, NextWonMonotonicShape DEF BecomeLeader,
            TermOwner, OwnerActive, LogHasTermAt
    <2>other_server. CASE owner # i
        BY <2>other_server, TermOwnerStable, NextWonMonotonicShape DEF BecomeLeader
    <2> QED BY <2>changed_server, <2>other_server
<1>client_request. \A i \in Server, v \in Value:
        ClientRequest(i, v) /\
            TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    <2> SUFFICES ASSUME NEW i \in Server, NEW v \in Value,
                         ClientRequest(i, v),
                         TermOwner(owner, term, index)
                PROVE  TermOwner(owner, term, index)'
        OBVIOUS
    <2>changed_server. CASE owner = i
        <3> USE <2>changed_server
        <3>1. Won(owner, term)' BY NextWonMonotonicShape
        <3>2. /\ currentTerm'[owner] = currentTerm[owner]
              /\ state'[owner] = state[owner]
              /\ log'[owner] = Append(log[owner],
                    [term |-> currentTerm[owner], value |-> v])
            BY DEF ClientRequest
        <3>3. OwnerActive(owner, term)' =>
                LogHasTermAt(owner, term, index)
            BY <3>2 DEF TermOwner, OwnerActive
        <3>4. OwnerActive(owner, term)' =>
                LogHasTermAt(owner, term, index)'
            <4> SUFFICES ASSUME OwnerActive(owner, term)'
                         PROVE  LogHasTermAt(owner, term, index)'
                OBVIOUS
            <4>1. LogHasTermAt(owner, term, index) BY <3>3
            <4>2. /\ log[owner] \in Seq(LogEntry)
                  /\ [term |-> currentTerm[owner], value |-> v] \in LogEntry
                BY DEF TypeOK,
                    ServerVarsTypeOK, LogVarsTypeOK, LogEntry
            <4>3. index \in 1..Len(log[owner])
                BY <4>1, <4>2, LenProperties DEF LogHasTermAt
            <4>4. Append(log[owner],
                        [term |-> currentTerm[owner], value |-> v])[index]
                    = log[owner][index]
                BY <4>2, <4>3, AppendProperties
            <4>5. index \in DOMAIN log'[owner]
                BY <3>2, <4>2, <4>3, AppendProperties, LenProperties
            <4>6. log'[owner][index].term = term
                BY <3>2, <4>1, <4>4 DEF LogHasTermAt
            <4> QED BY <4>5, <4>6 DEF LogHasTermAt
        <3> QED BY <3>1, <3>2, <3>4 DEF TermOwner
    <2>other_server. CASE owner # i
        BY <2>other_server, TermOwnerStable, NextWonMonotonicShape DEF ClientRequest
    <2> QED BY <2>changed_server, <2>other_server
<1>commit. \A i \in Server:
        AdvanceCommitIndex(i) /\
            TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    BY DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        AppendEntries(i, j) /\
            TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    BY DEF AppendEntries, Send, WithMessage, WithMessages
<1>step_down. \A i \in Server:
        LeaderStepDown(i) /\
            TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    <2> SUFFICES ASSUME NEW i \in Server, 
                         LeaderStepDown(i), TermOwner(owner, term, index)
                PROVE  TermOwner(owner, term, index)'
        OBVIOUS
    <2>changed_server. CASE owner = i
        <3> USE owner = i
        <3> QED BY NextWonMonotonicShape
            DEF LeaderStepDown, TermOwner, OwnerActive
    <2>other_server. CASE owner # i
        <3> USE owner # i
        <3> QED BY TermOwnerStable, NextWonMonotonicShape DEF LeaderStepDown
    <2> QED BY <2>changed_server, <2>other_server
<1>receive. \A m \in messages:
        Receive(m) /\ TermOwner(owner, term, index) =>
            TermOwner(owner, term, index)'
    <2> SUFFICES ASSUME NEW m \in messages, Receive(m),
                         TermOwner(owner, term, index)
                PROVE  TermOwner(owner, term, index)'
        OBVIOUS
    <2>recipient. CASE owner = m.mdest
        <3> USE <2>recipient
        <3>1. Won(owner, term)' BY NextWonMonotonicShape
        <3>2. currentTerm[owner] <= currentTerm'[owner]
            BY MessageFieldsTypeOK, SMTT(30)
            DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                HandleRequestVoteResponse, HandleAppendEntriesRequest,
                HandleAppendEntriesResponse
        <3>3. /\ term <= currentTerm[owner]
              /\ term \in Nat
              /\ currentTerm[owner] \in Nat
              /\ currentTerm'[owner] \in Nat
            BY <3>2 DEF TermOwner, ServerVarsTypeOK
        <3>4. term <= currentTerm'[owner]
            BY <3>2, <3>3, NatLeqTransitive
        <3>5. \/ ~OwnerActive(owner, term)'
              \/ /\ currentTerm'[owner] = currentTerm[owner]
                    /\ state'[owner] = state[owner]
                    /\ log'[owner] = log[owner]
            BY MessageFieldsTypeOK, SMTT(30)
            DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                HandleRequestVoteResponse, HandleAppendEntriesRequest,
                HandleAppendEntriesResponse, OwnerActive
        <3> QED BY <3>1, <3>4, <3>5
            DEF TermOwner, OwnerActive, LogHasTermAt
    <2>other_server. CASE owner # m.mdest
        BY <2>other_server, TermOwnerStable, NextWonMonotonicShape, MessageFieldsTypeOK
        DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
            HandleRequestVoteResponse, HandleAppendEntriesRequest,
            HandleAppendEntriesResponse
    <2> QED BY <2>recipient, <2>other_server
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter
        DEF Next, vars

LEMMA AppendPreservesTermBound ==
    \A entries \in Seq(LogEntry), entry \in LogEntry, term \in Nat:
        /\ \A index \in DOMAIN entries: entries[index].term <= term
        /\ entry.term <= term
        => \A index \in DOMAIN Append(entries, entry):
            Append(entries, entry)[index].term <= term
<1> SUFFICES ASSUME NEW entries \in Seq(LogEntry), NEW entry \in LogEntry,
                      NEW term \in Nat,
                      \A oldIndex \in DOMAIN entries:
                          entries[oldIndex].term <= term,
                      entry.term <= term,
                      NEW index \in DOMAIN Append(entries, entry)
             PROVE  Append(entries, entry)[index].term <= term
    OBVIOUS
<1>1. /\ DOMAIN entries = 1..Len(entries)
       /\ DOMAIN Append(entries, entry) = 1..(Len(entries) + 1)
    BY AppendProperties, LenProperties
<1>old. CASE index \in DOMAIN entries
    BY <1>old, <1>1, AppendProperties
<1>new. CASE index \notin DOMAIN entries
    BY <1>new, <1>1, AppendProperties
<1> QED BY <1>old, <1>new

LEMMA SubSeqPreservesTermBound ==
    \A entries \in Seq(LogEntry), last, term \in Nat:
        /\ last <= Len(entries)
        /\ \A index \in DOMAIN entries: entries[index].term <= term
        => \A index \in DOMAIN SubSeq(entries, 1, last):
            SubSeq(entries, 1, last)[index].term <= term
    BY LenProperties, SubSeqProperties

LEMMA LogTermBoundInvNext ==
    /\ TypeOK
    /\ LogTermBoundInv
    /\ MessageTermBoundInv
    /\ [Next]_vars
    => LogTermBoundInv'
<1> SUFFICES ASSUME TypeOK, LogTermBoundInv, MessageTermBoundInv, [Next]_vars
             PROVE LogTermBoundInv'
    OBVIOUS
<1> USE MessageFieldsTypeOK,
        AppendProperties, ElementOfSeq, LenProperties
    DEF TypeOK, MsgTypeOK,
        ServerVarsTypeOK, LogVarsTypeOK, LogTermBoundInv,
        MessageTermBoundInv
<1>stutter. UNCHANGED vars => LogTermBoundInv'
    BY DEF vars
<1>restart. \A i \in Server:
        Restart(i) => LogTermBoundInv'
    BY DEF Restart
<1>timeout. \A i \in Server:
        Timeout(i) => LogTermBoundInv'
    <2> SUFFICES ASSUME NEW i \in Server, Timeout(i),
                         NEW k \in Server, NEW index \in DOMAIN log'[k]
                PROVE  log'[k][index].term <= currentTerm'[k]
        BY DEF LogTermBoundInv
    <2>changed_server. CASE k = i
        <3> USE <2>changed_server
        <3>1. log'[k] = log[k] BY DEF Timeout
        <3>2. currentTerm'[k] = currentTerm[k] + 1
            BY DEF Timeout, TypeOK,
                ServerVarsTypeOK
        <3>3. log[k][index].term <= currentTerm[k]
            BY <3>1 DEF LogTermBoundInv
        <3>4. currentTerm[k] \in Nat
            BY DEF TypeOK,
                ServerVarsTypeOK
        <3>5. log'[k][index].term = log[k][index].term
            BY <3>1
        <3>6. log[k][index].term \in Nat
            BY <3>1, ElementOfSeq
            DEF TypeOK, LogVarsTypeOK, LogEntry
        <3>7. currentTerm[k] <= currentTerm'[k]
            BY <3>2, <3>4
        <3>8. currentTerm'[k] \in Nat BY <3>2, <3>4
        <3> QED BY <3>3, <3>5, <3>6, <3>7, <3>8,
            NatLeqTransitive
    <2>other_server. CASE k # i
        BY <2>other_server DEF Timeout
    <2> QED BY <2>changed_server, <2>other_server
<1>leader. \A i \in Server:
        BecomeLeader(i) => LogTermBoundInv'
    BY DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        ClientRequest(i, v) => LogTermBoundInv'
    <2> SUFFICES ASSUME NEW i \in Server, NEW v \in Value,
                         ClientRequest(i, v),
                         NEW k \in Server, NEW index \in DOMAIN log'[k]
                PROVE  log'[k][index].term <= currentTerm'[k]
        BY DEF LogTermBoundInv
    <2>changed_server. CASE k = i
        <3> USE <2>changed_server
        <3>1. /\ log[i] \in Seq(LogEntry)
              /\ currentTerm[i] \in Nat
              /\ [term |-> currentTerm[i], value |-> v] \in LogEntry
            BY DEF TypeOK,
                ServerVarsTypeOK, LogVarsTypeOK, LogEntry
        <3>2. \A oldIndex \in DOMAIN log[i]:
                log[i][oldIndex].term <= currentTerm[i]
            BY DEF LogTermBoundInv
        <3>3. [term |-> currentTerm[i], value |-> v].term <= currentTerm[i]
            BY <3>1, SMT
        <3>4. \A newIndex \in
                    DOMAIN Append(log[i],
                        [term |-> currentTerm[i], value |-> v]):
                Append(log[i],
                    [term |-> currentTerm[i], value |-> v])[newIndex].term
                    <= currentTerm[i]
            BY <3>1, <3>2, <3>3, AppendPreservesTermBound, Zenon
        <3> QED BY <3>4 DEF ClientRequest
    <2>other_server. CASE k # i
        BY <2>other_server DEF ClientRequest
    <2> QED BY <2>changed_server, <2>other_server
<1>commit. \A i \in Server:
        AdvanceCommitIndex(i) => LogTermBoundInv'
    BY DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        AppendEntries(i, j) => LogTermBoundInv'
    BY DEF AppendEntries
<1>step_down. \A i \in Server:
        LeaderStepDown(i) => LogTermBoundInv'
    BY DEF LeaderStepDown
<1>receive. \A m \in messages:
        Receive(m) => LogTermBoundInv'
    <2>update_term. \A m \in messages:
            UpdateTerm(m.mdest, m.msource, m) =>
                LogTermBoundInv'
        <3> SUFFICES ASSUME NEW m \in messages,
                             UpdateTerm(m.mdest, m.msource, m),
                             NEW k \in Server,
                             NEW index \in DOMAIN log'[k]
                    PROVE  log'[k][index].term <= currentTerm'[k]
            BY DEF LogTermBoundInv
        <3>changed_server. CASE k = m.mdest
            <4> USE <3>changed_server
            <4>1. log'[k] = log[k] BY DEF UpdateTerm
            <4>2. currentTerm'[k] = m.mterm
                BY MessageFieldsTypeOK
                DEF UpdateTerm, TypeOK,
                    MsgTypeOK, ServerVarsTypeOK
            <4>3. log[k][index].term <= currentTerm[k]
                BY <4>1 DEF LogTermBoundInv
            <4>4. /\ log'[k][index].term = log[k][index].term
                  /\ m.mterm > currentTerm[k]
                BY <4>1, MessageFieldsTypeOK DEF UpdateTerm
            <4>5. /\ log[k][index].term \in Nat
                  /\ currentTerm[k] \in Nat
                  /\ m.mterm \in Nat
                BY <4>1, MessageFieldsTypeOK, ElementOfSeq
                DEF TypeOK, MsgTypeOK,
                    ServerVarsTypeOK, LogVarsTypeOK, LogEntry
            <4> QED BY <4>2, <4>3, <4>4, <4>5,
                NatLeqTransitive
        <3>other_server. CASE k # m.mdest
            BY <3>other_server DEF UpdateTerm, LogTermBoundInv
        <3> QED BY <3>changed_server, <3>other_server
    <2>request_vote_request. \A m \in messages:
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => LogTermBoundInv'
        BY DEF HandleRequestVoteRequest
    <2>request_vote_response. \A m \in messages:
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => LogTermBoundInv'
        BY DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => LogTermBoundInv'
        <3> SUFFICES ASSUME NEW m \in messages,
                             m.mtype = AppendEntriesRequest,
                             HandleAppendEntriesRequest(
                                 m.mdest, m.msource, m),
                             NEW k \in Server,
                             NEW index \in DOMAIN log'[k]
                    PROVE  log'[k][index].term <= currentTerm'[k]
            BY DEF LogTermBoundInv
        <3>recipient. CASE k = m.mdest
            <4> USE <3>recipient
            <4>1. /\ log[k] \in Seq(LogEntry)
                  /\ currentTerm[k] \in Nat
                  /\ \A oldIndex \in DOMAIN log[k]:
                        log[k][oldIndex].term <= currentTerm[k]
                BY MessageFieldsTypeOK
                DEF TypeOK, LogVarsTypeOK,
                    ServerVarsTypeOK, LogTermBoundInv
            <4>2. \A entryIndex \in DOMAIN m.mentries:
                    m.mentries[entryIndex].term <= m.mterm
                BY DEF MessageTermBoundInv
            <4>3. /\ currentTerm'[k] = currentTerm[k]
                  /\ \/ log'[k] = log[k]
                     \/ /\ log'[k] =
                                Append(SubSeq(log[k], 1, m.mprevLogIndex), m.mentries[1])
                        /\ m.mprevLogIndex \in Nat
                        /\ m.mprevLogIndex <= Len(log[k])
                        /\ m.mentries # << >>
                        /\ m.mterm = currentTerm[k]
                BY MessageFieldsTypeOK, SMTT(30)
                DEF HandleAppendEntriesRequest,
                    TypeOK, MsgTypeOK
            <4>unchanged. CASE log'[k] = log[k]
                BY <4>unchanged, <4>1, <4>3
            <4>changed. CASE log'[k] # log[k]
                <5> USE <4>changed
                <5>1. /\ log'[k] =
                            Append(SubSeq(log[k], 1, m.mprevLogIndex), m.mentries[1])
                       /\ m.mentries # << >>
                       /\ m.mterm = currentTerm[k]
                    BY <4>3
                <5>2. \A newIndex \in
                            DOMAIN SubSeq(log[k], 1, m.mprevLogIndex):
                        SubSeq(log[k], 1, m.mprevLogIndex)[newIndex].term
                            <= currentTerm[k]
                    BY <4>1, <4>3, SubSeqPreservesTermBound
                <5>3. SubSeq(log[k], 1, m.mprevLogIndex) \in Seq(LogEntry)
                    BY <4>1, <4>3, SubSeqTypeOK
                <5>entry_sequence. /\ m.mentries \in Seq(LogEntry)
                                    /\ DOMAIN m.mentries = 1..Len(m.mentries)
                                    /\ Len(m.mentries) > 0
                    BY <5>1, MessageFieldsTypeOK, EmptySeq, LenProperties
                    DEF TypeOK, MsgTypeOK
                <5>entry_index. 1 \in DOMAIN m.mentries
                    BY <5>entry_sequence
                <5>4. /\ m.mentries[1] \in LogEntry
                       /\ m.mentries[1].term <= currentTerm[k]
                    BY <4>2, <5>1, <5>entry_sequence, <5>entry_index,
                        ElementOfSeq
                <5>5. \A newIndex \in
                            DOMAIN Append(SubSeq(log[k], 1, m.mprevLogIndex), m.mentries[1]):
                        Append(SubSeq(log[k], 1, m.mprevLogIndex), m.mentries[1])[newIndex].term
                            <= currentTerm[k]
                    BY <5>2, <5>3, <5>4,
                        AppendPreservesTermBound, Zenon
                <5> QED BY <4>3, <5>1, <5>5
            <4> QED BY <4>unchanged, <4>changed
        <3>other_server. CASE k # m.mdest
            BY <3>other_server
            DEF HandleAppendEntriesRequest, LogTermBoundInv
        <3> QED BY <3>recipient, <3>other_server
    <2>append_entries_response. \A m \in messages:
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => LogTermBoundInv'
        BY DEF HandleAppendEntriesResponse
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response DEF Receive, HandleMsg
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter
        DEF Next, vars

LEMMA AppendEntriesPayloadShape ==
    TypeOK => \A i, j \in Server:
        \A index \in DOMAIN AppendEntriesEntries(i, j):
            /\ nextIndex[i][j] + index - 1 \in DOMAIN log[i]
            /\ AppendEntriesEntries(i, j)[index] =
                log[i][nextIndex[i][j] + index - 1]
<1> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, TypeOK,
                      NEW index \in DOMAIN AppendEntriesEntries(i, j)
             PROVE  /\ nextIndex[i][j] + index - 1 \in DOMAIN log[i]
                    /\ AppendEntriesEntries(i, j)[index] =
                        log[i][nextIndex[i][j] + index - 1]
    OBVIOUS
<1>1. /\ AppendEntriesEntries(i, j) \in Seq(LogEntry)
       /\ DOMAIN AppendEntriesEntries(i, j) =
            1..Len(AppendEntriesEntries(i, j))
    BY AppendEntriesEntriesTypeOK, LenProperties DEF TypeOK
<1>2. /\ nextIndex[i][j] \in Nat \ {0}
       /\ AppendEntriesLastEntry(i, j) \in Nat
       /\ AppendEntriesLastEntry(i, j) <= Len(log[i])
    BY AppendEntriesLastEntryTypeOK
    DEF TypeOK, LeaderVarsTypeOK
<1>3. \A position \in
            nextIndex[i][j]..AppendEntriesLastEntry(i, j):
        log[i][position] \in LogEntry
    BY <1>2, ElementOfSeq DEF TypeOK, LogVarsTypeOK
<1>4. Len(AppendEntriesEntries(i, j)) =
        IF nextIndex[i][j] <= AppendEntriesLastEntry(i, j)
        THEN AppendEntriesLastEntry(i, j) - nextIndex[i][j] + 1
        ELSE 0
    BY <1>2, <1>3, SubSeqProperties DEF AppendEntriesEntries
<1>5. nextIndex[i][j] + index - 1 \in DOMAIN log[i]
    BY <1>1, <1>2, <1>4, LenProperties
    DEF TypeOK, LogVarsTypeOK
<1>6. AppendEntriesEntries(i, j)[index] =
        log[i][nextIndex[i][j] + index - 1]
    BY <1>1, <1>2, <1>3, <1>4, SubSeqProperties
    DEF AppendEntriesEntries
<1> QED BY <1>5, <1>6

LEMMA MessageTermBoundInvNext ==
    /\ TypeOK
    /\ LogTermBoundInv
    /\ MessageTermBoundInv
    /\ [Next]_vars
    => MessageTermBoundInv'
<1> SUFFICES ASSUME TypeOK, LogTermBoundInv, MessageTermBoundInv, [Next]_vars
             PROVE MessageTermBoundInv'
    OBVIOUS
<1> USE MessageFieldsTypeOK
    DEF TypeOK, MsgTypeOK,
        MessageTermBoundInv
<1>frame. UNCHANGED messages => MessageTermBoundInv'
    OBVIOUS
<1>timeout. \A i \in Server:
        Timeout(i) => MessageTermBoundInv'
    BY DEF Timeout, WithMessages, RequestVoteRequests
<1>append_entries. \A i, j \in Server:
        AppendEntries(i, j) => MessageTermBoundInv'
    BY AppendEntriesPayloadShape, SMTT(30)
    DEF LogTermBoundInv, AppendEntries, Send, WithMessage, WithMessages, AppendEntriesMessage
<1>receive. \A m \in messages:
        Receive(m) => MessageTermBoundInv'
    BY SMTT(30)
    DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesRequest,
        HandleAppendEntriesResponse, Send, WithMessage, WithMessages
<1> QED BY <1>frame, <1>timeout, <1>append_entries, <1>receive
    DEF Next, vars, Restart, BecomeLeader, ClientRequest, AdvanceCommitIndex, LeaderStepDown

LEMMA OldLogEntryOwnerNext ==
    /\ TypeOK
    /\ LogElectionInv
    /\ TermOwnerMonotonic
    => \A i \in Server:
        \A index \in DOMAIN log[i]:
            \A entryTerm \in {log[i][index].term}:
                \E owner \in Server:
                    TermOwner(owner, entryTerm, index)'
<1> SUFFICES ASSUME NEW i \in Server, NEW index \in DOMAIN log[i],
                      NEW entryTerm \in {log[i][index].term},
                      TypeOK, LogElectionInv, TermOwnerMonotonic
             PROVE  \E owner \in Server:
                        TermOwner(owner, entryTerm, index)'
    OBVIOUS
<1>1. \E owner \in Server:
        TermOwner(owner, entryTerm, index)
    BY DEF LogElectionInv
<1> PICK owner \in Server:
        TermOwner(owner, entryTerm, index) BY <1>1
<1>2. /\ entryTerm \in Nat
       /\ index \in Nat
    BY ElementOfSeq, LenProperties
    DEF TypeOK, LogVarsTypeOK, LogEntry
<1>3. TermOwner(owner, entryTerm, index)'
    BY <1>2 DEF TermOwnerMonotonic
<1> QED BY <1>3

LEMMA UnchangedLogPreservesLogElectionInv ==
    /\ TypeOK
    /\ LogElectionInv
    /\ TermOwnerMonotonic
    /\ UNCHANGED log
    => LogElectionInv'
<1> SUFFICES ASSUME TypeOK, LogElectionInv, TermOwnerMonotonic, UNCHANGED log,
                      NEW i \in Server, NEW index \in DOMAIN log'[i]
             PROVE  \E owner \in Server:
                        TermOwner(owner, log[i][index].term, index)'
    BY DEF LogElectionInv
<1>1. /\ index \in DOMAIN log[i]
       /\ log'[i][index].term = log[i][index].term
    BY SMT
<1>2. \E owner \in Server:
        TermOwner(owner, log[i][index].term, index)
    BY <1>1 DEF LogElectionInv
<1> PICK owner \in Server:
        TermOwner(owner, log[i][index].term, index) BY <1>2
<1>3. /\ log[i][index].term \in Nat
       /\ index \in Nat
    BY <1>1, ElementOfSeq, LenProperties
    DEF TypeOK, LogVarsTypeOK, LogEntry
<1>4. TermOwner(owner, log[i][index].term, index)'
    BY <1>1, <1>3 DEF TermOwnerMonotonic
<1> QED BY <1>4

LEMMA UnchangedMessagesPreserveMessageElectionInv ==
    /\ TypeOK
    /\ MessageElectionInv
    /\ TermOwnerMonotonic
    /\ UNCHANGED messages
    => MessageElectionInv'
<1> SUFFICES ASSUME TypeOK, MessageElectionInv, TermOwnerMonotonic, UNCHANGED messages,
                      NEW m \in messages',
                      m.mtype = AppendEntriesRequest,
                      NEW index \in DOMAIN m.mentries
             PROVE  \E owner \in Server:
                        TermOwner(owner, m.mentries[index].term,
                                  m.mprevLogIndex + index)'
    BY DEF MessageElectionInv
<1>1. \E owner \in Server:
        TermOwner(owner, m.mentries[index].term,
                  m.mprevLogIndex + index)
    BY DEF MessageElectionInv
<1> PICK owner \in Server:
        TermOwner(owner, m.mentries[index].term,
                  m.mprevLogIndex + index) BY <1>1
<1>2. /\ m.mentries[index].term \in Nat
       /\ m.mprevLogIndex + index \in Nat
    BY MessageFieldsTypeOK, ElementOfSeq, LenProperties
    DEF TypeOK, MsgTypeOK, LogEntry
<1>3. TermOwner(owner, m.mentries[index].term,
                m.mprevLogIndex + index)'
    BY <1>2 DEF TermOwnerMonotonic
<1> QED BY <1>3

LEMMA NoNewAppendRequestsPreserveMessageElectionInv ==
    /\ TypeOK
    /\ MessageElectionInv
    /\ TermOwnerMonotonic
    /\ MessagesMonotonic
    /\ \A m \in messages' \ messages: m.mtype # AppendEntriesRequest
    => MessageElectionInv'
<1> SUFFICES ASSUME TypeOK, MessageElectionInv, TermOwnerMonotonic,
                      messages \subseteq messages',
                      \A newMessage \in messages' \ messages:
                          newMessage.mtype # AppendEntriesRequest,
                      NEW m \in messages',
                      m.mtype = AppendEntriesRequest,
                      NEW index \in DOMAIN m.mentries
             PROVE  \E owner \in Server:
                        TermOwner(owner, m.mentries[index].term,
                                  m.mprevLogIndex + index)'
    BY DEF MessageElectionInv, MessagesMonotonic
<1>1. m \in messages BY SMT
<1>2. \E owner \in Server:
        TermOwner(owner, m.mentries[index].term,
                  m.mprevLogIndex + index)
    BY <1>1 DEF MessageElectionInv
<1> PICK owner \in Server:
        TermOwner(owner, m.mentries[index].term,
                  m.mprevLogIndex + index) BY <1>2
<1>3. /\ m.mentries[index].term \in Nat
       /\ m.mprevLogIndex + index \in Nat
    BY <1>1, MessageFieldsTypeOK, ElementOfSeq, LenProperties
    DEF TypeOK, MsgTypeOK, LogEntry
<1>4. TermOwner(owner, m.mentries[index].term,
                m.mprevLogIndex + index)'
    BY <1>3 DEF TermOwnerMonotonic
<1> QED BY <1>4

LEMMA LogElectionInvNext ==
    /\ TypeOK
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ ActiveLeaderWonInv
    /\ TermOwnerMonotonic
    /\ [Next]_vars
    => LogElectionInv'
<1> SUFFICES ASSUME TypeOK, LogElectionInv, MessageElectionInv, ActiveLeaderWonInv, TermOwnerMonotonic, [Next]_vars
             PROVE LogElectionInv'
    OBVIOUS
<1> USE MessageFieldsTypeOK,
        AppendProperties, ElementOfSeq, LenProperties
    DEF TypeOK, MsgTypeOK,
        ServerVarsTypeOK, LogVarsTypeOK, LogElectionInv, MessageElectionInv,
        TermOwner, OwnerActive, LogHasTermAt
<1>stutter. UNCHANGED vars => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF vars
<1>restart. \A i \in Server:
        [Next]_vars /\ Restart(i) => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF Restart
<1>timeout. \A i \in Server:
        [Next]_vars /\ Timeout(i) => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF Timeout
<1>leader. \A i \in Server:
        [Next]_vars /\ BecomeLeader(i) => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        [Next]_vars /\ ClientRequest(i, v) =>
            LogElectionInv'
    <2> SUFFICES ASSUME NEW i \in Server, NEW v \in Value,
                         [Next]_vars, ClientRequest(i, v),
                         NEW k \in Server, NEW index \in DOMAIN log'[k]
                PROVE  \E owner \in Server:
                    TermOwner(owner, log[k][index].term, index)'
        BY Zenon DEF LogElectionInv
    <2>other_server. CASE k # i
        <3> USE <2>other_server
        <3>1. /\ index \in DOMAIN log[k]
              /\ log'[k][index].term = log[k][index].term
            BY DEF ClientRequest
        <3> QED BY <3>1, OldLogEntryOwnerNext
    <2>changed_server. CASE k = i
        <3> USE <2>changed_server
        <3>old_entry. CASE index \in DOMAIN log[k]
            <4> USE <3>old_entry
            <4>1. log'[k][index].term = log[k][index].term
                BY AppendProperties DEF ClientRequest,
                    TypeOK, LogVarsTypeOK,
                    LogEntry
            <4> QED BY <4>1, OldLogEntryOwnerNext
        <3>new_entry. CASE index \notin DOMAIN log[k]
            <4> USE <3>new_entry
            <4>1. /\ log'[k] = Append(log[k],
                            [term |-> currentTerm[k], value |-> v])
                  /\ currentTerm'[k] = currentTerm[k]
                  /\ state'[k] = Leader
                BY DEF ClientRequest
            <4>2. /\ log[k] \in Seq(LogEntry)
                  /\ [term |-> currentTerm[k], value |-> v] \in LogEntry
                  /\ DOMAIN log[k] = 1..Len(log[k])
                  /\ DOMAIN Append(log[k],
                        [term |-> currentTerm[k], value |-> v]) =
                        1..(Len(log[k]) + 1)
                BY AppendProperties, LenProperties
                DEF TypeOK,
                    ServerVarsTypeOK, LogVarsTypeOK, LogEntry
            <4>3. index = Len(log[k]) + 1 BY <4>1, <4>2
            <4>4. log'[k][index].term = currentTerm[k]
                BY <4>1, <4>2, <4>3, AppendProperties
            <4>5. Won(k, currentTerm[k])
                BY DEF ClientRequest, ActiveLeaderWonInv
            <4>6. Won(k, log[k][index].term)'
                BY <4>4, <4>5, NextWonMonotonicShape
            <4>7. TermOwner(k, log[k][index].term, index)'
                BY <4>1, <4>4, <4>6 DEF TermOwner, OwnerActive, LogHasTermAt
            <4> QED BY <4>7
        <3> QED BY <3>old_entry, <3>new_entry
    <2> QED BY <2>other_server, <2>changed_server
<1>commit. \A i \in Server:
        [Next]_vars /\ AdvanceCommitIndex(i) =>
            LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        [Next]_vars /\ AppendEntries(i, j) =>
            LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF AppendEntries
<1>step_down. \A i \in Server:
        [Next]_vars /\ LeaderStepDown(i) =>
            LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF LeaderStepDown
<1>receive. \A m \in messages:
        [Next]_vars /\ Receive(m) => LogElectionInv'
    <2>update_term. \A m \in messages:
            [Next]_vars /\
                UpdateTerm(m.mdest, m.msource, m) => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF UpdateTerm
    <2>request_vote_request. \A m \in messages:
            /\ [Next]_vars
            /\ m.mtype = RequestVoteRequest
            /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF HandleRequestVoteRequest
    <2>request_vote_response. \A m \in messages:
            /\ [Next]_vars
            /\ m.mtype = RequestVoteResponse
            /\ HandleRequestVoteResponse(m.mdest, m.msource, m)
            => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF HandleRequestVoteResponse
    <2>append_entries_request. \A m \in messages:
            /\ [Next]_vars
            /\ m.mtype = AppendEntriesRequest
            /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            => LogElectionInv'
        <3> SUFFICES ASSUME NEW m \in messages,
                             [Next]_vars, m.mtype = AppendEntriesRequest,
                             HandleAppendEntriesRequest(
                                 m.mdest, m.msource, m),
                             NEW k \in Server,
                             NEW index \in DOMAIN log'[k]
                    PROVE  \E owner \in Server:
                        TermOwner(owner, log[k][index].term, index)'
            BY Zenon DEF LogElectionInv
        <3>other_server. CASE k # m.mdest
            <4> USE <3>other_server
            <4>1. /\ index \in DOMAIN log[k]
                  /\ log'[k][index].term = log[k][index].term
                BY DEF HandleAppendEntriesRequest
            <4> QED BY <4>1, OldLogEntryOwnerNext
        <3>recipient. CASE k = m.mdest
            <4> USE <3>recipient
            <4>1. \/ log'[k] = log[k]
                  \/ /\ log'[k] =
                            Append(SubSeq(log[k], 1, m.mprevLogIndex), m.mentries[1])
                     /\ m.mentries # << >>
                     /\ m.mprevLogIndex \in Nat
                     /\ m.mprevLogIndex <= Len(log[k])
                     /\ m.mterm = currentTerm[k]
                BY MessageFieldsTypeOK, SMTT(30)
                DEF HandleAppendEntriesRequest,
                    TypeOK, MsgTypeOK
            <4>2. \/ /\ index \in DOMAIN log[k]
                        /\ log'[k][index].term = log[k][index].term
                  \/ /\ m.mentries # << >>
                        /\ index = m.mprevLogIndex + 1
                        /\ log'[k][index].term = m.mentries[1].term
                <5>unchanged. CASE log'[k] = log[k]
                    BY <5>unchanged, <4>1
                <5>changed. CASE log'[k] # log[k]
                    <6> USE <5>changed
                    <6>1. /\ log'[k] =
                                Append(SubSeq(log[k], 1, m.mprevLogIndex), m.mentries[1])
                           /\ m.mentries # << >>
                           /\ m.mprevLogIndex \in Nat
                           /\ m.mprevLogIndex <= Len(log[k])
                        BY  <4>1
                    <6>2. /\ log[k] \in Seq(LogEntry)
                          /\ m.mentries \in Seq(LogEntry)
                          /\ DOMAIN log[k] = 1..Len(log[k])
                          /\ DOMAIN m.mentries = 1..Len(m.mentries)
                          /\ DOMAIN log'[k] = 1..(m.mprevLogIndex + 1)
                        BY <6>1, MessageFieldsTypeOK, EmptySeq,
                            ElementOfSeq, AppendProperties, LenProperties,
                            SubSeqProperties
                        DEF TypeOK, MsgTypeOK, LogVarsTypeOK
                    <6>preserved. CASE index \in 1..m.mprevLogIndex
                        <7> USE <6>preserved
                        <7>1. /\ index \in DOMAIN SubSeq(log[k], 1, m.mprevLogIndex)
                              /\ index \in DOMAIN log[k]
                        BY <6>1, <6>2, SubSeqProperties
                        <7>2. log'[k][index] =
                                SubSeq(log[k], 1, m.mprevLogIndex)[index]
                        BY <6>1, <6>2, <7>1,
                            AppendProperties, SubSeqProperties
                        <7>3. SubSeq(log[k], 1, m.mprevLogIndex)[index]
                                = log[k][index]
                        BY <6>2, <7>1, SubSeqProperties
                        <7> QED BY <6>1, <7>2, <7>3
                    <6>appended. CASE index \notin 1..m.mprevLogIndex
                        <7> USE <6>appended
                        <7>1. index = m.mprevLogIndex + 1
                            BY <6>1, <6>2
                        <7>2. log'[k][index] = m.mentries[1]
                        BY <6>1, <6>2, <7>1, AppendProperties, SubSeqProperties
                        <7>3. /\ m.mentries # << >>
                              /\ log'[k][index].term = m.mentries[1].term
                        BY <6>1, <7>1, <7>2
                        <7> QED BY <7>1, <7>3
                    <6> QED BY <6>preserved, <6>appended
                <5> QED BY <5>unchanged, <5>changed
            <4>preserved. CASE /\ index \in DOMAIN log[k]
                               /\ log'[k][index].term = log[k][index].term
                <5> USE <4>preserved
                <5>1. /\ index \in DOMAIN log[k]
                      /\ log'[k][index].term = log[k][index].term
                    OBVIOUS
                <5> QED BY <5>1, OldLogEntryOwnerNext
            <4>appended. CASE /\ m.mentries # << >>
                                 /\ index = m.mprevLogIndex + 1
                                 /\ log'[k][index].term = m.mentries[1].term
                <5> USE <4>appended
                <5>1. /\ m.mentries # << >>
                      /\ index = m.mprevLogIndex + 1
                      /\ log'[k][index].term = m.mentries[1].term
                    OBVIOUS
                <5>2. /\ m.mentries \in Seq(LogEntry)
                      /\ DOMAIN m.mentries = 1..Len(m.mentries)
                      /\ Len(m.mentries) > 0
                    BY MessageFieldsTypeOK, EmptySeq, LenProperties
                    DEF TypeOK, MsgTypeOK
                <5>3. 1 \in DOMAIN m.mentries BY <5>2
                <5>4. m.mentries[1] \in LogEntry
                    BY <5>2, <5>3, ElementOfSeq
                <5>5. /\ m.mentries[1].term \in Nat
                      /\ m.mprevLogIndex \in Nat
                      /\ m.mprevLogIndex + 1 \in Nat
                    BY <5>4, MessageFieldsTypeOK
                    DEF TypeOK, MsgTypeOK, LogEntry
                <5> PICK entryTerm \in Nat:
                        entryTerm = m.mentries[1].term BY <5>5
                <5> PICK entryIndex \in Nat:
                        entryIndex = m.mprevLogIndex + 1 BY <5>5
                <5>6. \E owner \in Server:
                        TermOwner(owner, entryTerm, entryIndex)
                    BY <5>3 DEF MessageElectionInv
                <5> PICK owner \in Server:
                        TermOwner(owner, entryTerm, entryIndex) BY <5>6
                <5>7. TermOwner(owner, entryTerm, entryIndex) BY SMT
                <5>8. /\ owner \in Server
                      /\ entryTerm \in Nat
                      /\ entryIndex \in Nat
                      /\ [Next]_vars
                      /\ TermOwner(owner, entryTerm, entryIndex)
                    BY <5>7
                <5>9. TermOwner(owner, entryTerm, entryIndex)'
                    BY ONLY <5>8, TermOwnerMonotonic, SMT DEF TermOwnerMonotonic
                <5> QED BY <5>1, <5>9
            <4> QED BY <4>2, <4>preserved, <4>appended
        <3> QED BY <3>other_server, <3>recipient
    <2>append_entries_response. \A m \in messages:
            /\ [Next]_vars
            /\ m.mtype = AppendEntriesResponse
            /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
            => LogElectionInv'
    BY UnchangedLogPreservesLogElectionInv DEF HandleAppendEntriesResponse
    <2> QED BY <2>update_term, <2>request_vote_request,
        <2>request_vote_response, <2>append_entries_request,
        <2>append_entries_response DEF Receive, HandleMsg
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter, SMT
        DEF Next, vars

LEMMA MessageElectionInvNext ==
    /\ TypeOK
    /\ LogElectionInv
    /\ MessageElectionInv
    /\ TermOwnerMonotonic
    /\ [Next]_vars
    => MessageElectionInv'
<1> SUFFICES ASSUME TypeOK, LogElectionInv, MessageElectionInv, TermOwnerMonotonic, [Next]_vars
             PROVE MessageElectionInv'
    OBVIOUS
<1> USE AppendEntriesPayloadShape, MessageFieldsTypeOK,
        LenProperties
    DEF Next, vars, TypeOK, MsgTypeOK,
        LeaderVarsTypeOK, LogElectionInv, MessageElectionInv
<1>stutter. UNCHANGED vars => MessageElectionInv'
    BY UnchangedMessagesPreserveMessageElectionInv 
<1>restart. \A i \in Server:
        Restart(i) => MessageElectionInv'
    BY UnchangedMessagesPreserveMessageElectionInv DEF Restart
<1>timeout. \A i \in Server:
        Timeout(i) => MessageElectionInv'
    BY NoNewAppendRequestsPreserveMessageElectionInv
    DEF Timeout, WithMessages, RequestVoteRequests, MessagesMonotonic
<1>leader. \A i \in Server:
        BecomeLeader(i) => MessageElectionInv'
    BY UnchangedMessagesPreserveMessageElectionInv DEF BecomeLeader
<1>client_request. \A i \in Server, v \in Value:
        ClientRequest(i, v) => MessageElectionInv'
    BY UnchangedMessagesPreserveMessageElectionInv DEF ClientRequest
<1>commit. \A i \in Server:
        AdvanceCommitIndex(i) => MessageElectionInv'
    BY UnchangedMessagesPreserveMessageElectionInv DEF AdvanceCommitIndex
<1>append_entries. \A i, j \in Server:
        [Next]_vars /\ AppendEntries(i, j) =>
            MessageElectionInv'
    <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server,
                         [Next]_vars, AppendEntries(i, j),
                         NEW m \in messages',
                         m.mtype = AppendEntriesRequest,
                         NEW index \in DOMAIN m.mentries
                PROVE  \E owner \in Server:
                    TermOwner(owner, m.mentries[index].term,
                              m.mprevLogIndex + index)'
        BY Zenon DEF MessageElectionInv
    <2>old_message. CASE m \in messages
        <3> USE <2>old_message
        <3>1. \E owner \in Server:
                TermOwner(owner, m.mentries[index].term,
                          m.mprevLogIndex + index)
            BY DEF MessageElectionInv
        <3> PICK owner \in Server:
                TermOwner(owner, m.mentries[index].term,
                          m.mprevLogIndex + index) BY <3>1
        <3>2. /\ m.mentries[index].term \in Nat
               /\ m.mprevLogIndex + index \in Nat
            BY MessageFieldsTypeOK, ElementOfSeq, LenProperties
            DEF TypeOK, MsgTypeOK, LogEntry
        <3>3. TermOwner(owner, m.mentries[index].term,
                        m.mprevLogIndex + index) BY SMT
        <3>4. TermOwner(owner, m.mentries[index].term,
                        m.mprevLogIndex + index)'
            BY <3>2, <3>3 DEF TermOwnerMonotonic
        <3> QED BY <3>4
    <2>new_message. CASE m \notin messages
        <3> USE <2>new_message
        <3>1. m = AppendEntriesMessage(i, j)
            BY DEF AppendEntries, Send, WithMessage, WithMessages
        <3>2. /\ nextIndex[i][j] + index - 1 \in DOMAIN log[i]
              /\ AppendEntriesEntries(i, j)[index] =
                    log[i][nextIndex[i][j] + index - 1]
            BY <3>1, AppendEntriesPayloadShape
            DEF AppendEntriesMessage
        <3>3. /\ m.mentries = AppendEntriesEntries(i, j)
              /\ m.mprevLogIndex = nextIndex[i][j] - 1
            BY <3>1 DEF AppendEntriesMessage
        <3>4. /\ index \in Nat
              /\ nextIndex[i][j] \in Nat \ {0}
            BY <3>3, AppendEntriesEntriesTypeOK, LenProperties
            DEF TypeOK, LeaderVarsTypeOK
        <3>5. /\ m.mentries[index].term =
                    log[i][nextIndex[i][j] + index - 1].term
              /\ m.mprevLogIndex + index =
                    nextIndex[i][j] + index - 1
            BY <3>2, <3>3, <3>4
        <3> QED BY <3>2, <3>5, OldLogEntryOwnerNext
    <2> QED BY <2>old_message, <2>new_message
<1>step_down. \A i \in Server:
        LeaderStepDown(i) => MessageElectionInv'
    BY UnchangedMessagesPreserveMessageElectionInv DEF LeaderStepDown
<1>receive. \A m \in messages:
        Receive(m) => MessageElectionInv'
    BY NoNewAppendRequestsPreserveMessageElectionInv
    DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesRequest,
        HandleAppendEntriesResponse, Send, WithMessage, WithMessages,
        MessagesMonotonic
<1> QED BY <1>restart, <1>timeout, <1>leader, <1>client_request,
        <1>commit, <1>append_entries, <1>step_down, <1>receive,
        <1>stutter

LEMMA CurrentTermMonotonicNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ [Next]_vars
    => CurrentTermMonotonic
<1> SUFFICES ASSUME ServerVarsTypeOK, MsgTypeOK, [Next]_vars, NEW server \in Server
             PROVE currentTerm[server] <= currentTerm'[server]
    BY DEF CurrentTermMonotonic
<1>types. /\ currentTerm \in [Server -> Nat]
            /\ messages \subseteq Message
    BY DEF MsgTypeOK, ServerVarsTypeOK
<1>fields. \A m \in messages:
        /\ m.mdest \in Server
        /\ m.mterm \in Nat
    BY <1>types, MessageFieldsTypeOK
<1>handlers. \A m \in messages:
        HandleMsg(m.mdest, m.msource, m) => UNCHANGED currentTerm
    BY DEF HandleMsg, HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse
<1>timeout. CASE \E i \in Server: Timeout(i)
    BY <1>timeout, TimeoutCurrentTermShape
<1>update. CASE \E m \in messages: UpdateTerm(m.mdest, m.msource, m)
    BY <1>update, <1>types, <1>fields, SMT DEF UpdateTerm
<1>unchanged. CASE UNCHANGED currentTerm
    BY <1>unchanged, <1>types
<1> QED BY <1>timeout, <1>update, <1>unchanged, <1>handlers
    DEF Next, vars, Restart, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, AppendEntries, LeaderStepDown, Receive

LEMMA MatchIndexMonotonicNext ==
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ [Next]_vars
    => MatchIndexMonotonic
<1>frame. LeaderVarsTypeOK /\ UNCHANGED matchIndex => MatchIndexMonotonic
    BY SMT DEF LeaderVarsTypeOK, MatchIndexMonotonic
<1>restart. \A i \in Server:
        ServerVarsTypeOK /\ LeaderVarsTypeOK /\ Restart(i) => MatchIndexMonotonic
    BY SMT DEF Restart, ServerVarsTypeOK, LeaderVarsTypeOK, MatchIndexMonotonic
<1>leader. \A i \in Server:
        ServerVarsTypeOK /\ LeaderVarsTypeOK /\ BecomeLeader(i) => MatchIndexMonotonic
    <2> SUFFICES ASSUME NEW i \in Server, ServerVarsTypeOK,
                        LeaderVarsTypeOK, BecomeLeader(i)
                 PROVE MatchIndexMonotonic
        OBVIOUS
    <2>shape. /\ state[i] = Candidate
               /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
        BY DEF BecomeLeader
    <2>other. \A leader \in Server:
            state[leader] = Leader => leader # i
        BY ONLY <2>shape, ServerStatesDistinct, SMT
    <2> QED BY ONLY <2>shape, <2>other, LeaderVarsTypeOK, SMT
        DEF LeaderVarsTypeOK, MatchIndexMonotonic
<1>response. \A m \in messages:
        /\ LeaderVarsTypeOK
        /\ MsgTypeOK
        /\ m.mtype = AppendEntriesResponse
        /\ HandleAppendEntriesResponse(m.mdest, m.msource, m)
        => MatchIndexMonotonic
    <2> SUFFICES ASSUME NEW m \in messages, LeaderVarsTypeOK, MsgTypeOK,
                        m.mtype = AppendEntriesResponse,
                        HandleAppendEntriesResponse(m.mdest, m.msource, m)
                 PROVE MatchIndexMonotonic
        OBVIOUS
    <2>fields. /\ m.mdest \in Server /\ m.msource \in Server
                /\ m.mmatchIndex \in Nat
        BY MessageFieldsTypeOK DEF MsgTypeOK
    <2>shape. \/ UNCHANGED matchIndex
               \/ /\ matchIndex' = [matchIndex EXCEPT
                                      ![m.mdest][m.msource] = m.mmatchIndex]
                  /\ matchIndex[m.mdest][m.msource] < m.mmatchIndex
        BY DEF HandleAppendEntriesResponse
    <2> QED BY ONLY <2>fields, <2>shape,
            matchIndex \in [Server -> [Server -> Nat]], SMT
        DEF LeaderVarsTypeOK, MatchIndexMonotonic
<1>receive. \A m \in messages:
        LeaderVarsTypeOK /\ MsgTypeOK /\ Receive(m) => MatchIndexMonotonic
    BY <1>frame, <1>response
    DEF Receive, HandleMsg, UpdateTerm, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesRequest
<1> QED BY <1>frame, <1>restart, <1>leader, <1>receive
    DEF Next, vars, Timeout, ClientRequest, AdvanceCommitIndex, AppendEntries, LeaderStepDown

-----------------------------------------------------------------------

THEOREM InductiveInvariantInvariant == Spec => []InductiveInvariant
<1>types. TypeOK /\ NextIndexBound /\ [Next]_vars => TypeOK'
    BY TypeOKNext
<1>owners. TypeOK /\ NextIndexBound /\ [Next]_vars => TermOwnerMonotonic
    BY <1>types, TermOwnerMonotonicNext DEF TypeOK
<1>activeLeader. ActiveVotesInv /\ LeaderQuorumInv => ActiveLeaderWonInv
    BY ActiveVotesAndLeaderQuorumImpliesActiveLeaderWon
<1>next.
    /\ TypeOK /\ SendInvariant /\ MatchIndexBelowNextIndex /\ AcknowledgedNextIndexInv
    /\ NextIndexBound /\ RequestIndexBound /\ ResponseTermBound /\ ResponseIndexBound
    /\ VoteCurrentInv /\ VoteForUniqueInv /\ ActiveVotesInv /\ LeaderQuorumInv
    /\ LogElectionInv /\ MessageElectionInv /\ LogTermBoundInv /\ MessageTermBoundInv
    /\ RequestCommitIndexBound
    /\ [Next]_vars
    => InductiveInvariant'
    BY <1>types, <1>owners, <1>activeLeader,
        SendInvariantNext, RequestIndexBoundNext,
        ResponseTermBoundNext, ResponseIndexBoundNext, NextIndexBoundNext,
        MatchIndexBelowNextIndexNext, AcknowledgedNextIndexInvNext,
        VoteInvariantsNext, ActiveVotesInvNext, LeaderQuorumInvNext,
        LogElectionInvNext, MessageElectionInvNext,
        LogTermBoundInvNext, MessageTermBoundInvNext, RequestCommitIndexBoundNext
    DEF InductiveInvariant, TypeOK
<1> QED BY InductiveInvariantInit, <1>next, PTL DEF InductiveInvariant, Spec

THEOREM ActiveLeaderWonInvariant == Spec => []ActiveLeaderWonInv
    BY InductiveInvariantInvariant, ActiveVotesAndLeaderQuorumImpliesActiveLeaderWon, PTL
    DEF InductiveInvariant

THEOREM VoteForUniqueInvariant == Spec => []VoteForUniqueInv
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant


THEOREM TypeOKInvariant == Spec => []TypeOK
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM MsgTypeOKInvariant == Spec => []MsgTypeOK
    BY TypeOKInvariant, PTL DEF TypeOK

THEOREM ServerVarsTypeOKInvariant == Spec => []ServerVarsTypeOK
    BY TypeOKInvariant, PTL DEF TypeOK

THEOREM CandidateVarsTypeOKInvariant == Spec => []CandidateVarsTypeOK
    BY TypeOKInvariant, PTL DEF TypeOK

THEOREM LeaderVarsTypeOKInvariant == Spec => []LeaderVarsTypeOK
    BY TypeOKInvariant, PTL DEF TypeOK

THEOREM LogVarsTypeOKInvariant == Spec => []LogVarsTypeOK
    BY TypeOKInvariant, PTL DEF TypeOK

THEOREM SendInvariantInvariant == Spec => []SendInvariant
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM MatchIndexBelowNextIndexInvariant == Spec => []MatchIndexBelowNextIndex
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM NextIndexBoundInvariant == Spec => []NextIndexBound
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM RequestIndexBoundInvariant == Spec => []RequestIndexBound
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM ResponseIndexBoundInvariant == Spec => []ResponseIndexBound
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM ActiveVotesInvariant == Spec => []ActiveVotesInv
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM LogElectionInvariant == Spec => []LogElectionInv
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM MessageElectionInvariant == Spec => []MessageElectionInv
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM LogTermBoundInvariant == Spec => []LogTermBoundInv
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM RequestCommitIndexBoundInvariant == Spec => []RequestCommitIndexBound
    BY InductiveInvariantInvariant, PTL DEF InductiveInvariant

THEOREM MatchIndexMonotonicProperty == Spec => [][MatchIndexMonotonic]_vars
    BY MatchIndexMonotonicNext, TypeOKInvariant, PTL DEF Spec, TypeOK

THEOREM CurrentTermMonotonicProperty == Spec => [][CurrentTermMonotonic]_vars
    BY CurrentTermMonotonicNext, ServerVarsTypeOKInvariant, MsgTypeOKInvariant, PTL DEF Spec

THEOREM MessagesMonotonicProperty == Spec => [][MessagesMonotonic]_vars
    BY MessagesMonotonicNext, PTL DEF Spec

=========================================================================
