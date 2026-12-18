----------------- MODULE proof_more_than_one_leader -----------------
\* proof_more_than_one_leader.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_electionsafety

LEMMA WonUniqueAndActiveLeaderWonImpliesMoreThanOneLeader ==
    /\ ServerVarsTypeOK
    /\ ActiveLeaderWonInv
    /\ WonUniqueInv
    => MoreThanOneLeaderInv
BY SMT DEF MoreThanOneLeaderInv, ActiveLeaderWonInv, WonUniqueInv, ServerVarsTypeOK

---------------------------------------------------------------------

THEOREM MoreThanOneLeaderInvariant ==
    Spec => []MoreThanOneLeaderInv
BY ServerVarsTypeOKInvariant, WonUniqueInvariant, ActiveLeaderWonInvariant,
    WonUniqueAndActiveLeaderWonImpliesMoreThanOneLeader, PTL

=====================================================================
