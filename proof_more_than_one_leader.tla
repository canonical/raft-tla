----------------- MODULE proof_more_than_one_leader -----------------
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
