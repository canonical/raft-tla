------------------ MODULE proof_library --------------------
\* proof_library.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS raft, TLAPS, SequenceTheorems, FiniteSetTheorems

\* Proof-only blocking threshold; election and replication quorums are unchanged.
Blocking(servers) ==
    /\ servers \subseteq Server
    /\ \A quorum \in Quorum: servers \cap quorum # {}

THEOREM QuorumsIntersect ==
    ASSUME NEW Q1 \in Quorum, NEW Q2 \in Quorum
    PROVE  Q1 \cap Q2 # {}
<1>1. /\ Q1 \subseteq Server
       /\ Q2 \subseteq Server
    BY DEF Quorum
<1>2. /\ Cardinality(Q1) * 2 > Cardinality(Server)
       /\ Cardinality(Q2) * 2 > Cardinality(Server)
    BY DEF Quorum
<1>3. Cardinality(Q1) + Cardinality(Q2) > Cardinality(Server)
    BY <1>1, <1>2, FS_Subset, FS_CardinalityType, ServerOK
<1> QED BY <1>1, <1>3, FS_MajoritiesIntersect, ServerOK

THEOREM QuorumSuperset ==
    \A smaller \in Quorum, larger \in SUBSET Server:
        smaller \subseteq larger => larger \in Quorum
<1> SUFFICES ASSUME NEW smaller \in Quorum,
                      NEW larger \in SUBSET Server, smaller \subseteq larger
             PROVE larger \in Quorum
    OBVIOUS
<1>1. /\ smaller \subseteq Server
       /\ Cardinality(smaller) * 2 > Cardinality(Server)
    BY SMT DEF Quorum
<1>2. /\ IsFiniteSet(larger)
       /\ Cardinality(smaller) <= Cardinality(larger)
    BY <1>1, ServerOK, FS_Subset, SMT
<1>3. /\ Cardinality(smaller) \in Nat
       /\ Cardinality(larger) \in Nat
       /\ Cardinality(Server) \in Nat
    BY <1>1, <1>2, ServerOK, FS_Subset, FS_CardinalityType, SMT
<1> QED BY <1>1, <1>2, <1>3, SMT DEF Quorum

THEOREM QuorumBlocking ==
    \A quorum \in Quorum: Blocking(quorum)
    BY QuorumsIntersect DEF Blocking, Quorum

THEOREM BlockingSuperset ==
    \A smaller, larger \in SUBSET Server:
        /\ Blocking(smaller)
        /\ smaller \subseteq larger
        => Blocking(larger)
    BY SMT DEF Blocking

THEOREM BlockingIntersectsQuorum ==
    \A servers \in SUBSET Server: \A quorum \in Quorum:
        Blocking(servers) => servers \cap quorum # {}
    BY DEF Blocking

THEOREM BoundedNatSetHasMaximum ==
    \A n \in Nat:
    \A S \in SUBSET (0..n):
        S # {} => \E maximum \in S: \A value \in S: maximum >= value
<1> DEFINE P(n) ==
        \A S \in SUBSET (0..n):
            S # {} => \E maximum \in S: \A value \in S: maximum >= value
<1>1. P(0) BY DEF P
<1>2. \A n \in Nat: P(n) => P(n + 1)
    <2>1. ASSUME NEW n \in Nat, P(n),
                 NEW S \in SUBSET (0..(n + 1)), S # {}
          PROVE  \E maximum \in S: \A value \in S: maximum >= value
        <3>in. CASE n + 1 \in S
            <4>1. \A value \in S: n + 1 >= value
                BY <3>in
            <4> QED BY <3>in, <4>1
        <3>out. CASE n + 1 \notin S
            <4> USE n + 1 \notin S
            <4>1. S \in SUBSET (0..n)
                BY <3>out
            <4> QED BY <3>out, <4>1, <2>1 DEF P
        <3> QED BY <3>in, <3>out
    <2> QED BY <2>1 DEF P
<1>3. \A n \in Nat: P(n)
    BY <1>1, <1>2, NatInduction, Isa
<1> QED BY <1>3 DEF P

THEOREM MaxOfBoundedNatSet ==
    ASSUME NEW n \in Nat, NEW S \in SUBSET (0..n), S # {}
    PROVE  /\ Max(S) \in S
           /\ Max(S) \in Nat
    BY BoundedNatSetHasMaximum DEF Max

THEOREM MaxOrZeroSubset ==
    \A bound \in Nat:
    \A smaller, larger \in SUBSET (0..bound):
        smaller \subseteq larger =>
            MaxOrZero(smaller) <= MaxOrZero(larger)
<1> SUFFICES ASSUME NEW bound \in Nat,
                      NEW smaller \in SUBSET (0..bound),
                      NEW larger \in SUBSET (0..bound),
                      smaller \subseteq larger
             PROVE  MaxOrZero(smaller) <= MaxOrZero(larger)
    OBVIOUS
<1>empty. CASE smaller = {}
    <2> USE smaller = {}
    <2>larger_empty. CASE larger = {}
        <3> USE larger = {}
        <3> QED BY DEF MaxOrZero
    <2>larger_nonempty. CASE larger # {}
        <3> USE larger # {}
        <3>1. Max(larger) \in Nat
            BY MaxOfBoundedNatSet
        <3> QED BY <3>1 DEF MaxOrZero
    <2> QED BY <2>larger_empty, <2>larger_nonempty
<1>nonempty. CASE smaller # {}
    <2> USE smaller # {}
    <2>1. larger # {} OBVIOUS
    <2>2. /\ Max(smaller) \in smaller
           /\ Max(larger) \in larger
        BY <2>1, MaxOfBoundedNatSet
    <2>3. Max(smaller) <= Max(larger)
        BY <2>2, BoundedNatSetHasMaximum DEF Max
    <2> QED BY <2>1, <2>3 DEF MaxOrZero
<1> QED BY <1>empty, <1>nonempty

THEOREM NatLeqTransitive ==
    \A x, y, z \in Nat:
        /\ x <= y
        /\ y <= z
        => x <= z
    BY SMT

THEOREM NatLtLeqPlusOne ==
    \A x, y, z \in Nat:
        /\ x < y
        /\ y <= z
        => x + 1 <= z
    BY SMT

THEOREM MaxUpperBound ==
    \A x, y, upper \in Nat:
        /\ x <= upper
        /\ y <= upper
        => Max({x, y}) <= upper
    BY DEF Max

THEOREM MinTypeOK ==
    \A x, y \in Nat:
        /\ Min({x, y}) \in Nat
        /\ Min({x, y}) <= x
        /\ Min({x, y}) <= y
<1>1. \A x, y \in Nat:
        \E minimum \in {x, y}: \A value \in {x, y}: minimum <= value
    OBVIOUS
<1> QED BY <1>1 DEF Min

THEOREM MaxTypeOK ==
    \A x, y \in Nat:
        /\ Max({x, y}) \in Nat
        /\ Max({x, y}) >= x
        /\ Max({x, y}) >= y
<1>1. \A x, y \in Nat:
        \E maximum \in {x, y}: \A value \in {x, y}: maximum >= value
    OBVIOUS
<1> QED BY <1>1 DEF Max

LEMMA SubSeqTypeOK ==
    ASSUME
        NEW S,
        NEW entries \in Seq(S),
        NEW first \in Nat \ {0},
        NEW last \in Nat,
        last <= Len(entries)
    PROVE SubSeq(entries, first, last) \in Seq(S)
BY ElementOfSeq, LenProperties, SubSeqProperties

LEMMA SequencePrefixEmpty ==
    ASSUME
        NEW S,
        NEW seq \in Seq(S)
    PROVE IsPrefix(<< >>, seq)
BY EmptySeq, LenProperties, SubSeqEmpty, SMT DEF IsPrefix

LEMMA SequencePrefixTake ==
    ASSUME NEW S, NEW entries \in Seq(S), NEW cut \in 0..Len(entries)
    PROVE /\ SubSeq(entries, 1, cut) \in Seq(S)
          /\ Len(SubSeq(entries, 1, cut)) = cut
          /\ IsPrefix(SubSeq(entries, 1, cut), entries)
<1>types. /\ cut \in Nat /\ Len(entries) \in Nat
    BY LenProperties, SMT
<1>elements. \A index \in 1..cut: entries[index] \in S
    BY <1>types, ElementOfSeq, SMT
<1>take. /\ SubSeq(entries, 1, cut) \in Seq(S)
         /\ Len(SubSeq(entries, 1, cut)) = cut
    BY <1>types, <1>elements, SubSeqProperties, SMT
<1> QED BY <1>take DEF IsPrefix

LEMMA SequencePrefixShorten ==
    ASSUME NEW S, NEW prefix \in Seq(S), NEW entries \in Seq(S),
           NEW cut \in 0..Len(prefix), IsPrefix(prefix, entries)
    PROVE SubSeq(prefix, 1, cut) = SubSeq(entries, 1, cut)
<1>types. /\ Len(prefix) \in Nat /\ Len(entries) \in Nat /\ cut \in Nat
          /\ Len(prefix) <= Len(entries)
          /\ prefix = SubSeq(entries, 1, Len(prefix))
    BY LenProperties, SMT DEF IsPrefix
<1>empty. CASE cut = 0
    BY <1>empty, SubSeqEmpty, SMT
<1>positive. CASE cut > 0
    <2>bounds. /\ 1 \in 1..Len(entries) /\ Len(prefix) \in 1..Len(entries)
               /\ 1 \in 1..Len(prefix) /\ cut \in 1..Len(prefix)
        BY <1>types, <1>positive, SMT
    <2> QED BY <1>types, <2>bounds, SubSeqOfSubSeq, SMT
<1> QED BY <1>empty, <1>positive, <1>types, SMT

LEMMA SequencePrefixTransitive ==
    ASSUME NEW S, NEW shorter \in Seq(S), NEW longer \in Seq(S),
           NEW entries \in Seq(S), IsPrefix(shorter, longer), IsPrefix(longer, entries)
    PROVE IsPrefix(shorter, entries)
<1>bounds. /\ Len(shorter) \in 0..Len(longer)
           /\ Len(shorter) <= Len(entries)
    BY LenProperties, SMT DEF IsPrefix
<1>prefix. SubSeq(longer, 1, Len(shorter)) = SubSeq(entries, 1, Len(shorter))
    BY <1>bounds, SequencePrefixShorten
<1> QED BY <1>bounds, <1>prefix DEF IsPrefix

LEMMA SequencePrefixesComparable ==
    ASSUME NEW S, NEW left \in Seq(S), NEW right \in Seq(S), NEW entries \in Seq(S),
           IsPrefix(left, entries), IsPrefix(right, entries)
    PROVE IsPrefix(left, right) \/ IsPrefix(right, left)
<1>types. /\ Len(left) \in Nat /\ Len(right) \in Nat
    BY LenProperties
<1>left. CASE Len(left) <= Len(right)
    <2>bound. Len(left) \in 0..Len(right) BY <1>types, <1>left, SMT
    <2>prefix. SubSeq(right, 1, Len(left)) = SubSeq(entries, 1, Len(left))
        BY <2>bound, SequencePrefixShorten
    <2> QED BY <1>left, <2>prefix DEF IsPrefix
<1>right. CASE Len(right) <= Len(left)
    <2>bound. Len(right) \in 0..Len(left) BY <1>types, <1>right, SMT
    <2>prefix. SubSeq(left, 1, Len(right)) = SubSeq(entries, 1, Len(right))
        BY <2>bound, SequencePrefixShorten
    <2> QED BY <1>right, <2>prefix DEF IsPrefix
<1> QED BY <1>left, <1>right, <1>types, SMT

LEMMA EqualSequencePrefixesShorten ==
    ASSUME NEW S, NEW left \in Seq(S), NEW right \in Seq(S),
           NEW endpoint \in 0..Len(left), NEW cut \in 0..endpoint,
           endpoint <= Len(right), SubSeq(left, 1, endpoint) = SubSeq(right, 1, endpoint)
    PROVE SubSeq(left, 1, cut) = SubSeq(right, 1, cut)
<1>types. /\ endpoint \in 0..Len(right) /\ cut \in Nat
    BY LenProperties, SMT
<1>take. /\ SubSeq(left, 1, endpoint) \in Seq(S)
          /\ Len(SubSeq(left, 1, endpoint)) = endpoint
          /\ IsPrefix(SubSeq(left, 1, endpoint), left)
          /\ IsPrefix(SubSeq(right, 1, endpoint), right)
    BY <1>types, SequencePrefixTake
<1> QED BY <1>take, SequencePrefixShorten

LEMMA SequencePrefixSuccessor ==
    ASSUME NEW S, NEW entries \in Seq(S), NEW cut \in 0..Len(entries), cut < Len(entries)
    PROVE SubSeq(entries, 1, cut + 1) = Append(SubSeq(entries, 1, cut), entries[cut + 1])
<1>types. /\ cut \in Nat /\ cut + 1 \in 1..Len(entries)
          /\ entries[cut + 1] \in S
    BY LenProperties, ElementOfSeq, SMT
<1>take. /\ SubSeq(entries, 1, cut) \in Seq(S)
         /\ Len(SubSeq(entries, 1, cut)) = cut
         /\ SubSeq(entries, 1, cut + 1) \in Seq(S)
         /\ Len(SubSeq(entries, 1, cut + 1)) = cut + 1
    BY <1>types, SequencePrefixTake, SMT
<1>pointwise. \A index \in 1..(cut + 1):
        SubSeq(entries, 1, cut + 1)[index] =
            Append(SubSeq(entries, 1, cut), entries[cut + 1])[index]
    <2> SUFFICES ASSUME NEW index \in 1..(cut + 1)
                 PROVE SubSeq(entries, 1, cut + 1)[index] =
                     Append(SubSeq(entries, 1, cut), entries[cut + 1])[index]
        BY SMT
    <2>old. CASE index <= cut
        <3>sub. /\ SubSeq(entries, 1, cut + 1)[index] = entries[index]
                 /\ SubSeq(entries, 1, cut)[index] = entries[index]
            BY <1>types, <1>take, <2>old, SubSeqProperties, SMT
        <3> QED BY <1>take, <2>old, <3>sub, AppendProperties, SMT
    <2>new. CASE index = cut + 1
        <3>sub. SubSeq(entries, 1, cut + 1)[index] = entries[index]
            BY <1>types, <1>take, <2>new, SubSeqProperties, SMT
        <3> QED BY <1>take, <2>new, <3>sub, AppendProperties, SMT
    <2> QED BY <2>old, <2>new, <1>types, SMT
<1> QED BY <1>types, <1>take, <1>pointwise, AppendProperties, SeqEqual, SMT

LEMMA EqualSequencePrefixesEntryEqual ==
    ASSUME NEW S, NEW left \in Seq(S), NEW right \in Seq(S),
           NEW endpoint \in Nat, NEW index \in Nat,
           endpoint <= Len(left), endpoint <= Len(right), index \in 1..endpoint,
           SubSeq(left, 1, endpoint) = SubSeq(right, 1, endpoint)
    PROVE left[index] = right[index]
<1>1. Len(left) \in Nat /\ Len(right) \in Nat
    BY LenProperties
<1>2. SubSeq(left, 1, endpoint)[index] = left[index]
    BY <1>1, SubSeqProperties, ElementOfSeq, 1 \in Int, Nat \subseteq Int
<1>3. SubSeq(right, 1, endpoint)[index] = right[index]
    BY <1>1, SubSeqProperties, ElementOfSeq, 1 \in Int, Nat \subseteq Int
<1> QED BY <1>2, <1>3

LEMMA AppendRetainsSequencePrefix ==
    ASSUME NEW S, NEW entries \in Seq(S), NEW entry \in S, NEW endpoint \in 1..Len(entries)
    PROVE SubSeq(Append(entries, entry), 1, endpoint) = SubSeq(entries, 1, endpoint)
<1>1. <<entry>> \in Seq(S)
    OBVIOUS
<1> QED BY <1>1, AppendIsConcat, SubSeqOfConcat1

LEMMA TruncateAppendRetainsPrefix ==
    ASSUME NEW S, NEW entries \in Seq(S), NEW entry \in S,
           NEW cut \in Nat, NEW endpoint \in 1..cut, cut <= Len(entries)
    PROVE /\ Append(SubSeq(entries, 1, cut), entry)[endpoint] = entries[endpoint]
          /\ SubSeq(Append(SubSeq(entries, 1, cut), entry), 1, endpoint)
                 = SubSeq(entries, 1, endpoint)
<1>1. Len(entries) \in Nat /\ cut \in 1..Len(entries)
    BY LenProperties
<1>2. SubSeq(entries, 1, cut) \in Seq(S) /\ Len(SubSeq(entries, 1, cut)) = cut
    BY <1>1, SubSeqProperties, ElementOfSeq, 1 \in Int, Nat \subseteq Int
<1>3. SubSeq(entries, 1, cut)[endpoint] = entries[endpoint]
    BY <1>1, SubSeqProperties, ElementOfSeq, 1 \in Int, Nat \subseteq Int
<1>4. Append(SubSeq(entries, 1, cut), entry)[endpoint] = entries[endpoint]
    BY <1>2, <1>3, AppendProperties
<1>5. SubSeq(Append(SubSeq(entries, 1, cut), entry), 1, endpoint)
         = SubSeq(SubSeq(entries, 1, cut), 1, endpoint)
    BY <1>2, AppendRetainsSequencePrefix
<1>6. SubSeq(SubSeq(entries, 1, cut), 1, endpoint) = SubSeq(entries, 1, endpoint)
    BY <1>1, <1>2, SubSeqOfSubSeq
<1> QED BY <1>4, <1>5, <1>6

LEMMA RemoveAppendedEntry ==
    ASSUME NEW S, NEW entry, NEW entries \in Seq(S)
    PROVE SubSeq(Append(entries, entry), 1, Len(Append(entries, entry)) - 1) = entries
<1>types. /\ entries \in Seq(S \cup {entry}) /\ entry \in S \cup {entry}
           /\ Len(entries) \in Nat
    BY SeqMonotonic, LenProperties, SMT
<1> QED BY <1>types, AppendProperties, SubSeqProperties, SeqEqual, SMT

=======================================================================
