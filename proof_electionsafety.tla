--------------------- MODULE proof_electionsafety ----------------------
\* proof_electionsafety.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_inductiveinvariant

\* Only one side needs a quorum: blocking support excludes any other winner.
\* Two blocking sets need not intersect, so neither side's Won is weakened.
BlockingVotesExcludeWinnerInv ==
    \A candidate, winner \in Server, term \in Nat, support \in SUBSET Server:
        /\ Blocking(support)
        /\ \A voter \in support: VoteFor(voter, candidate, term)
        /\ Won(winner, term)
        => candidate = winner

WonUniqueInv ==
    \A candidate1, candidate2 \in Server, term \in Nat:
        /\ Won(candidate1, term)
        /\ Won(candidate2, term)
        => candidate1 = candidate2

ActiveLeaderTermIndexInv ==
    \A leader \in Server: \A index:
        /\ state[leader] = Leader
        /\ \E owner \in Server: TermOwner(owner, currentTerm[leader], index)
        => LogHasTermAt(leader, currentTerm[leader], index)

LeaderTermIndexes(leader, server) ==
    {index \in DOMAIN log[server]: log[server][index].term = currentTerm[leader]}

LeaderTermIndexInclusionInv ==
    \A leader, server \in Server:
        state[leader] = Leader =>
            LeaderTermIndexes(leader, server) \subseteq LeaderTermIndexes(leader, leader)

------------------------------------------------------------------------

LEMMA VoteForUniqueImpliesBlockingVotesExcludeWinner ==
    VoteForUniqueInv => BlockingVotesExcludeWinnerInv
<1> SUFFICES ASSUME VoteForUniqueInv,
                      NEW candidate \in Server, NEW winner \in Server,
                      NEW term \in Nat, NEW support \in SUBSET Server,
                      Blocking(support),
                      \A voter \in support: VoteFor(voter, candidate, term),
                      Won(winner, term)
             PROVE candidate = winner
    BY DEF BlockingVotesExcludeWinnerInv
<1>1. PICK quorum \in Quorum:
        \A voter \in quorum: VoteFor(voter, winner, term)
    BY SMT DEF Won
<1>2. PICK voter \in support \cap quorum: TRUE
    BY <1>1, BlockingIntersectsQuorum, SMT
<1>3. /\ voter \in Server
       /\ VoteFor(voter, candidate, term)
       /\ VoteFor(voter, winner, term)
    BY <1>1, <1>2, SMT
<1> QED BY <1>3, SMT DEF VoteForUniqueInv

LEMMA BlockingVotesExcludeWinnerImpliesWonUnique ==
    BlockingVotesExcludeWinnerInv => WonUniqueInv
<1> SUFFICES ASSUME BlockingVotesExcludeWinnerInv,
                      NEW candidate1 \in Server, NEW candidate2 \in Server,
                      NEW term \in Nat,
                      Won(candidate1, term), Won(candidate2, term)
             PROVE  candidate1 = candidate2
    BY DEF WonUniqueInv
<1>1. PICK support \in Quorum:
        \A voter \in support: VoteFor(voter, candidate1, term)
    BY SMT DEF Won
<1>2. /\ support \in SUBSET Server
       /\ Blocking(support)
    BY <1>1, QuorumBlocking, SMT DEF Quorum
<1> QED BY <1>1, <1>2 DEF BlockingVotesExcludeWinnerInv

LEMMA WonUniqueAndActiveLeaderWonImpliesActiveLeaderTermIndex ==
    /\ ServerVarsTypeOK
    /\ WonUniqueInv
    /\ ActiveLeaderWonInv
    => ActiveLeaderTermIndexInv
<1> SUFFICES ASSUME ServerVarsTypeOK, WonUniqueInv, ActiveLeaderWonInv,
                    NEW leader \in Server, NEW index, state[leader] = Leader,
                    NEW owner \in Server, TermOwner(owner, currentTerm[leader], index)
             PROVE LogHasTermAt(leader, currentTerm[leader], index)
    BY DEF ActiveLeaderTermIndexInv
<1>won. Won(leader, currentTerm[leader])
    BY DEF ActiveLeaderWonInv
<1>self. owner = leader
    BY <1>won DEF TermOwner, ServerVarsTypeOK, WonUniqueInv
<1> QED BY <1>self DEF TermOwner, OwnerActive

LEMMA LogElectionAndActiveLeaderTermIndexImpliesLeaderTermIndexInclusion ==
    /\ LogElectionInv
    /\ ActiveLeaderTermIndexInv
    => LeaderTermIndexInclusionInv
<1> SUFFICES ASSUME LogElectionInv, ActiveLeaderTermIndexInv,
                    NEW leader \in Server, NEW server \in Server,
                    state[leader] = Leader, NEW index \in LeaderTermIndexes(leader, server)
             PROVE index \in LeaderTermIndexes(leader, leader)
    BY DEF LeaderTermIndexInclusionInv
<1>owner. \E owner \in Server: TermOwner(owner, currentTerm[leader], index)
    BY DEF LogElectionInv, LeaderTermIndexes
<1>atIndex. LogHasTermAt(leader, currentTerm[leader], index)
    BY <1>owner DEF ActiveLeaderTermIndexInv
<1> QED BY <1>atIndex DEF LeaderTermIndexes, LogHasTermAt

LEMMA LeaderTermIndexInclusionImpliesElectionSafety ==
    /\ LogVarsTypeOK
    /\ LeaderTermIndexInclusionInv
    => ElectionSafetyInv
<1> SUFFICES ASSUME LogVarsTypeOK, LeaderTermIndexInclusionInv,
                    NEW i \in Server, state[i] = Leader, NEW j \in Server
             PROVE MaxOrZero(LeaderTermIndexes(i, i)) >= MaxOrZero(LeaderTermIndexes(i, j))
    BY Zenon DEF ElectionSafetyInv, LeaderTermIndexes
<1> DEFINE leaderIndexes == LeaderTermIndexes(i, i)
           otherIndexes == LeaderTermIndexes(i, j)
<1>1. /\ log[i] \in Seq(LogEntry)
       /\ Len(log[i]) \in Nat
    BY LenProperties DEF LogVarsTypeOK
<1>3. otherIndexes \subseteq leaderIndexes
    BY DEF LeaderTermIndexInclusionInv, otherIndexes, leaderIndexes
<1>4. /\ leaderIndexes \in SUBSET (0..Len(log[i]))
       /\ otherIndexes \in SUBSET (0..Len(log[i]))
    BY <1>1, <1>3, LenProperties DEF leaderIndexes, LeaderTermIndexes
<1> QED BY <1>1, <1>3, <1>4, MaxOrZeroSubset

------------------------------------------------------------------------

THEOREM WonUniqueInvariant == Spec => []WonUniqueInv
BY VoteForUniqueInvariant, VoteForUniqueImpliesBlockingVotesExcludeWinner, BlockingVotesExcludeWinnerImpliesWonUnique, PTL

THEOREM ActiveLeaderTermIndexInvariant == Spec => []ActiveLeaderTermIndexInv
BY ServerVarsTypeOKInvariant, WonUniqueInvariant, ActiveLeaderWonInvariant,
    WonUniqueAndActiveLeaderWonImpliesActiveLeaderTermIndex, PTL

THEOREM ElectionSafetyInvariant == Spec => []ElectionSafetyInv
BY LogElectionInvariant, LogVarsTypeOKInvariant, ActiveLeaderTermIndexInvariant,
    LogElectionAndActiveLeaderTermIndexImpliesLeaderTermIndexInclusion,
    LeaderTermIndexInclusionImpliesElectionSafety, PTL

========================================================================
