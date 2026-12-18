--------------------- MODULE proof_commitindex ----------------------
\* proof_commitindex.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_inductiveinvariant

CandidateCurrentTermFree ==
    \A i \in Server:
        state[i] = Candidate =>
            \A index \in DOMAIN log[i]: log[i][index].term < currentTerm[i]

LeaderCommitPhaseInv ==
    \A i \in Server:
        state[i] = Leader =>
            \A index \in DOMAIN log[i]:
                log[i][index].term = currentTerm[i] =>
                    \/ commitIndex[i] < index
                    \/ commitIndex[i] \in AgreeIndexes(i)

LeaderNewCommitIndexBoundInv ==
    \A i \in Server:
        state[i] = Leader => commitIndex[i] <= NewCommitIndex(i)

AgreeIndexesMonotonic ==
    \A i \in Server:
        state[i] = Leader /\ state'[i] = Leader
        => AgreeIndexes(i) \subseteq AgreeIndexes(i)'

MonotonicCommitIndex ==
    \A i \in Server:
        commitIndex[i] <= commitIndex'[i] \/ Restart(i)

------------------------------------------------------------------------

LEMMA CandidateCurrentTermFreeInit == Init => CandidateCurrentTermFree
    BY ServerStatesDistinct, SMT
    DEF Init, InitServerVars, CandidateCurrentTermFree

LEMMA LeaderCommitPhaseInit == Init => LeaderCommitPhaseInv
    BY ServerStatesDistinct, SMT
    DEF Init, InitServerVars, LeaderCommitPhaseInv

LEMMA CandidateCurrentTermFreeNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LogTermBoundInv
    /\ CandidateCurrentTermFree
    /\ [Next]_vars
    => CandidateCurrentTermFree'
<1> USE ServerStatesDistinct
    DEF ServerVarsTypeOK, LogVarsTypeOK, CandidateCurrentTermFree
<1>timeout. \A i \in Server:
        /\ ServerVarsTypeOK
        /\ LogVarsTypeOK
        /\ LogTermBoundInv
        /\ CandidateCurrentTermFree
        /\ Timeout(i)
        => CandidateCurrentTermFree'
    <2> SUFFICES ASSUME NEW i \in Server, ServerVarsTypeOK, LogVarsTypeOK, LogTermBoundInv,
                          CandidateCurrentTermFree, Timeout(i),
                          NEW j \in Server, state'[j] = Candidate,
                          NEW index \in DOMAIN log'[j]
                 PROVE log'[j][index].term < currentTerm'[j]
        BY SMT
    <2>timed_out. CASE j = i
        <3>bound. log[j][index].term <= currentTerm[j]
            BY <2>timed_out, SMT DEF LogTermBoundInv, Timeout
        <3>terms. /\ currentTerm'[j] = currentTerm[j] + 1
                  /\ currentTerm[j] \in Nat
                  /\ log'[j] = log[j]
            BY <2>timed_out, SMT DEF Timeout
        <3>entry. log[j][index].term \in Nat
            BY <3>terms, ElementOfSeq, SMT DEF LogEntry
        <3> QED BY <3>bound, <3>terms, <3>entry, SMT
    <2>other. CASE j # i
        BY <2>other, SMT DEF Timeout
    <2> QED BY <2>timed_out, <2>other, SMT
<1>others.
        /\ ServerVarsTypeOK
        /\ LogVarsTypeOK
        /\ MsgTypeOK
        /\ CandidateCurrentTermFree
        /\ \/ UNCHANGED vars
           \/ \E i \in Server: Restart(i)
           \/ \E i \in Server: BecomeLeader(i)
           \/ \E i \in Server, v \in Value: ClientRequest(i, v)
           \/ \E i \in Server: AdvanceCommitIndex(i)
           \/ \E i, j \in Server: AppendEntries(i, j)
           \/ \E i \in Server: LeaderStepDown(i)
           \/ \E m \in messages: Receive(m)
        => CandidateCurrentTermFree'
    BY MessageFieldsTypeOK, SMT
    DEF vars, Restart, BecomeLeader, ClientRequest, AdvanceCommitIndex,
        AppendEntries, LeaderStepDown, Receive, UpdateTerm, HandleMsg,
        HandleRequestVoteRequest, HandleRequestVoteResponse,
        HandleAppendEntriesRequest, HandleAppendEntriesResponse, MsgTypeOK
<1> QED BY <1>timeout, <1>others, SMT DEF Next

LEMMA NextContinuingLeaderLogShape ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    => \A i \in Server:
        /\ state[i] = Leader
        /\ state'[i] = Leader
        /\ [Next]_vars
        => /\ currentTerm'[i] = currentTerm[i]
           /\ \/ log'[i] = log[i]
              \/ \E v \in Value:
                 log'[i] = Append(log[i], [term |-> currentTerm[i], value |-> v])
BY MessageFieldsTypeOK, ServerStatesDistinct
DEF ServerVarsTypeOK, LogVarsTypeOK, MsgTypeOK, Next, vars,
    Restart, Timeout, BecomeLeader, ClientRequest, AdvanceCommitIndex,
    AppendEntries, LeaderStepDown, Receive, UpdateTerm, HandleMsg,
    HandleRequestVoteRequest, HandleRequestVoteResponse,
    HandleAppendEntriesRequest, HandleAppendEntriesResponse

LEMMA AgreeIndexesMonotonicNext ==
    /\ LogVarsTypeOK /\ LogVarsTypeOK'
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK /\ LeaderVarsTypeOK'
    /\ MatchIndexMonotonic
    /\ [Next]_vars
    => AgreeIndexesMonotonic
<1> SUFFICES ASSUME ServerVarsTypeOK, LeaderVarsTypeOK, LogVarsTypeOK, MsgTypeOK,
                      LeaderVarsTypeOK', LogVarsTypeOK', MatchIndexMonotonic,
                      [Next]_vars, NEW i \in Server,
                      state[i] = Leader, state'[i] = Leader,
                      NEW index \in AgreeIndexes(i)
             PROVE index \in AgreeIndexes(i)'
    BY SMT DEF AgreeIndexesMonotonic
<1>log. Len(log[i]) <= Len(log'[i])
    BY NextContinuingLeaderLogShape, AppendProperties, LenProperties, SMT
    DEF LogVarsTypeOK
<1>match. \A j \in Server: matchIndex[i][j] <= matchIndex'[i][j]
    BY DEF MatchIndexMonotonic
<1>types. /\ Len(log[i]) \in Nat
          /\ Len(log'[i]) \in Nat
          /\ index \in Nat
          /\ \A j \in Server:
             /\ matchIndex[i][j] \in Nat
             /\ matchIndex'[i][j] \in Nat
    BY LenProperties, SMT
    DEF LogVarsTypeOK, LeaderVarsTypeOK, AgreeIndexes
<1>bounds. /\ index \in 1..Len(log'[i])
           /\ Agree(i, index) \in Quorum
    BY <1>log, <1>types, SMT DEF AgreeIndexes
<1>growth. /\ Agree(i, index) \subseteq Agree(i, index)'
           /\ Agree(i, index)' \subseteq Server
    BY <1>match, <1>types DEF Agree
<1>quorum. Agree(i, index)' \in Quorum
    BY <1>bounds, <1>growth, QuorumSuperset
<1> QED BY <1>bounds, <1>quorum DEF AgreeIndexes

LEMMA LeaderCommitPhaseImpliesLeaderNewCommitIndexBound ==
    /\ LogVarsTypeOK
    /\ LeaderCommitPhaseInv
    => LeaderNewCommitIndexBoundInv
<1> SUFFICES ASSUME NEW i \in Server, LogVarsTypeOK,
                      LeaderCommitPhaseInv, state[i] = Leader
             PROVE commitIndex[i] <= NewCommitIndex(i)
    BY DEF LeaderNewCommitIndexBoundInv
<1>unchanged. CASE NewCommitIndex(i) = commitIndex[i]
    BY <1>unchanged, SMT DEF LogVarsTypeOK
<1>changed. CASE NewCommitIndex(i) # commitIndex[i]
    <2>max. /\ AgreeIndexes(i) # {}
             /\ NewCommitIndex(i) = Max(AgreeIndexes(i))
             /\ Max(AgreeIndexes(i)) \in AgreeIndexes(i)
             /\ log[i][Max(AgreeIndexes(i))].term = currentTerm[i]
        BY <1>changed, MaxAgreeIndexesTypeOK, SMT DEF NewCommitIndex
    <2>types. /\ log[i] \in Seq(LogEntry)
               /\ commitIndex[i] \in Nat
               /\ Max(AgreeIndexes(i)) \in Nat
        BY <2>max, MaxAgreeIndexesTypeOK, SMT DEF LogVarsTypeOK
    <2>phase. commitIndex[i] < Max(AgreeIndexes(i))
               \/ commitIndex[i] \in AgreeIndexes(i)
        BY <2>max, <2>types, LenProperties, SMT
        DEF LeaderCommitPhaseInv, AgreeIndexes
    <2> QED BY <2>phase, <2>max, BoundedNatSetHasMaximum, AgreeIndexesTypeOK, SMT
        DEF Max
<1> QED BY <1>unchanged, <1>changed, SMT

LEMMA LeaderCommitPhaseNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ CommitIndexBound
    /\ CandidateCurrentTermFree
    /\ LeaderCommitPhaseInv
    /\ AgreeIndexesMonotonic
    /\ [Next]_vars
    => LeaderCommitPhaseInv'
<1> SUFFICES ASSUME ServerVarsTypeOK, LogVarsTypeOK, MsgTypeOK,
                      CommitIndexBound, CandidateCurrentTermFree, LeaderCommitPhaseInv,
                      AgreeIndexesMonotonic,
                      [Next]_vars, NEW i \in Server, state'[i] = Leader,
                      NEW index \in DOMAIN log'[i],
                      log'[i][index].term = currentTerm'[i]
             PROVE commitIndex'[i] < index \/ commitIndex'[i] \in AgreeIndexes(i)'
    BY DEF LeaderCommitPhaseInv
<1>new_leader. CASE state[i] # Leader
    <2>election. /\ state[i] = Candidate
                  /\ log'[i] = log[i]
                  /\ currentTerm'[i] = currentTerm[i]
        <3>receive. CASE \E m \in messages: Receive(m)
            <4> PICK m \in messages: Receive(m) BY <3>receive
            <4>dest. m.mdest \in Server BY MessageFieldsTypeOK DEF MsgTypeOK
            <4> QED BY <1>new_leader, <4>dest, ServerStatesDistinct, SMT
                DEF ServerVarsTypeOK, Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
                    HandleRequestVoteResponse, HandleAppendEntriesRequest, HandleAppendEntriesResponse
        <3>other. CASE ~(\E m \in messages: Receive(m))
            BY <1>new_leader, <3>other, ServerStatesDistinct, SMT
            DEF ServerVarsTypeOK, Next, vars, Restart, Timeout, BecomeLeader,
                ClientRequest, AdvanceCommitIndex, AppendEntries, LeaderStepDown
        <3> QED BY <3>receive, <3>other
    <2> QED BY <2>election
        DEF CandidateCurrentTermFree, ServerVarsTypeOK
<1>continuing. CASE state[i] = Leader
    <2>agreement. AgreeIndexes(i) \subseteq AgreeIndexes(i)'
        BY <1>continuing DEF AgreeIndexesMonotonic
    <2>commit. \/ commitIndex'[i] = commitIndex[i]
               \/ /\ AgreeIndexes(i) # {}
                  /\ commitIndex'[i] = Max(AgreeIndexes(i))
        BY <1>continuing, MessageFieldsTypeOK, ServerStatesDistinct
        DEF ServerVarsTypeOK, LogVarsTypeOK, MsgTypeOK,
            Next, vars, Restart, Timeout, BecomeLeader, ClientRequest,
            AdvanceCommitIndex, NewCommitIndex, AppendEntries,
            LeaderStepDown, Receive, UpdateTerm, HandleMsg,
            HandleRequestVoteRequest, HandleRequestVoteResponse,
            HandleAppendEntriesRequest, HandleAppendEntriesResponse
    <2>changed. CASE commitIndex'[i] # commitIndex[i]
        BY <2>commit, <2>agreement, <2>changed, MaxAgreeIndexesTypeOK
    <2>unchanged. CASE commitIndex'[i] = commitIndex[i]
        <3>entry. /\ index \in Nat
                  /\ currentTerm'[i] = currentTerm[i]
                  /\ \/ /\ index \in DOMAIN log[i]
                        /\ log'[i][index] = log[i][index]
                     \/ Len(log[i]) < index
            BY <1>continuing, NextContinuingLeaderLogShape,
                ClientLogEntryTypeOK, AppendProperties, LenProperties, SMT
            DEF LogVarsTypeOK
        <3>phase. commitIndex[i] < index \/ commitIndex[i] \in AgreeIndexes(i)
            BY <3>entry, <1>continuing, LenProperties
            DEF LeaderCommitPhaseInv, CommitIndexBound, LogVarsTypeOK
        <3> QED BY <3>phase, <2>unchanged, <2>agreement
    <2> QED BY <2>changed, <2>unchanged
<1> QED BY <1>new_leader, <1>continuing

LEMMA MonotonicCommitIndexNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ LeaderNewCommitIndexBoundInv
    /\ [Next]_vars
    => MonotonicCommitIndex
<1>restart. \A i \in Server:
        /\ LogVarsTypeOK
        /\ Restart(i)
        => MonotonicCommitIndex
    BY DEF LogVarsTypeOK, Restart, MonotonicCommitIndex
<1>advance. \A i \in Server:
        /\ LogVarsTypeOK
        /\ LeaderNewCommitIndexBoundInv
        /\ AdvanceCommitIndex(i)
        => MonotonicCommitIndex
    BY SMT
    DEF LogVarsTypeOK, LeaderNewCommitIndexBoundInv,
        AdvanceCommitIndex, MonotonicCommitIndex
<1>receive. \A m \in messages:
        /\ LogVarsTypeOK
        /\ MsgTypeOK
        /\ Receive(m)
        => MonotonicCommitIndex
    BY MessageFieldsTypeOK
    DEF LogVarsTypeOK, MsgTypeOK,
        Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
        HandleRequestVoteResponse, HandleAppendEntriesRequest,
        HandleAppendEntriesResponse, MonotonicCommitIndex
<1>others.
        /\ LogVarsTypeOK
        /\ \/ UNCHANGED vars
           \/ \E i \in Server: Timeout(i)
           \/ \E i \in Server: BecomeLeader(i)
           \/ \E i \in Server, v \in Value: ClientRequest(i, v)
           \/ \E i, j \in Server: AppendEntries(i, j)
           \/ \E i \in Server: LeaderStepDown(i)
        => MonotonicCommitIndex
    BY DEF LogVarsTypeOK, vars, Timeout, BecomeLeader,
        ClientRequest, AppendEntries, LeaderStepDown, MonotonicCommitIndex
<1> QED BY <1>restart, <1>advance, <1>receive, <1>others DEF Next

------------------------------------------------------------------------

THEOREM CandidateCurrentTermFreeInvariant == Spec => []CandidateCurrentTermFree
    BY CandidateCurrentTermFreeInit, CandidateCurrentTermFreeNext,
        ServerVarsTypeOKInvariant, LogVarsTypeOKInvariant,
        MsgTypeOKInvariant, LogTermBoundInvariant, PTL DEF Spec

THEOREM AgreeIndexesMonotonicProperty == Spec => [][AgreeIndexesMonotonic]_vars
<1>match. Spec => [][MatchIndexMonotonic]_vars
    <2>stutter. LeaderVarsTypeOK /\ UNCHANGED vars => MatchIndexMonotonic
        BY SMT DEF LeaderVarsTypeOK, MatchIndexMonotonic, vars
    <2> QED BY <2>stutter, MatchIndexMonotonicProperty, LeaderVarsTypeOKInvariant, PTL
<1> QED BY <1>match, AgreeIndexesMonotonicNext,
    ServerVarsTypeOKInvariant, LeaderVarsTypeOKInvariant,
    LogVarsTypeOKInvariant, MsgTypeOKInvariant, PTL DEF Spec

=====================================================================
