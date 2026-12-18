------------------------- MODULE proof_log_term_monotonic -------------------------
\* proof_log_term_monotonic.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_inductiveinvariant

OrderedLogTerms(entries) ==
    \A first, last \in DOMAIN entries:
        first <= last => entries[first].term <= entries[last].term

LogTermsMonotonic == \A server \in Server: OrderedLogTerms(log[server])

\* A nonempty request orders its first entry after its preceding entry.
MessageTermsMonotonic ==
    \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ m.mprevLogIndex > 0
        /\ m.mentries # << >>
        => m.mprevLogTerm <= m.mentries[1].term

---------------------------------------------------------------------

USE MessageTypesDistinct

THEOREM LogTermsMonotonicInit == Init => LogTermsMonotonic
    BY DEF Init, InitLogVars, LogTermsMonotonic, OrderedLogTerms

THEOREM MessageTermsMonotonicInit == Init => MessageTermsMonotonic
    BY DEF Init, InitLogVars, MessageTermsMonotonic

LEMMA AppendPreservesLogTermsMonotonic ==
    \A entries \in Seq(LogEntry), entry \in LogEntry:
        /\ OrderedLogTerms(entries)
        /\ \A index \in DOMAIN entries: entries[index].term <= entry.term
        => OrderedLogTerms(Append(entries, entry))
<1> SUFFICES ASSUME NEW entries \in Seq(LogEntry), NEW entry \in LogEntry,
                    OrderedLogTerms(entries),
                    \A index \in DOMAIN entries:
                        entries[index].term <= entry.term,
                    NEW first \in DOMAIN Append(entries, entry),
                    NEW last \in DOMAIN Append(entries, entry),
                    first <= last
             PROVE Append(entries, entry)[first].term <=
                       Append(entries, entry)[last].term
    BY DEF OrderedLogTerms
<1>old_last. CASE last \in DOMAIN entries
    BY <1>old_last, AppendProperties DEF OrderedLogTerms
<1>new_last. CASE last \notin DOMAIN entries
    <2>domain. /\ DOMAIN entries = 1..Len(entries)
            /\ DOMAIN Append(entries, entry) = 1..(Len(entries) + 1)
        BY AppendProperties, LenProperties
    <2>last_index. last = Len(entries) + 1
        BY <1>new_last, <2>domain
    <2>last_entry. Append(entries, entry)[last] = entry
        BY <2>last_index, AppendProperties
    <2>old_first. CASE first \in DOMAIN entries
        BY <2>old_first, <2>last_entry, AppendProperties
    <2>new_first. CASE first \notin DOMAIN entries
        <3>first_index. first = Len(entries) + 1
            BY <2>new_first, <2>domain
        <3>entry_type. entry.term \in Nat BY DEF LogEntry
        <3> QED BY <2>last_index, <3>first_index, <3>entry_type
    <2> QED BY <2>old_first, <2>new_first
<1> QED BY <1>old_last, <1>new_last

LEMMA ClientRequestPreservesLogTermsMonotonic ==
    /\ LogVarsTypeOK
    /\ ServerVarsTypeOK
    /\ LogTermBoundInv
    /\ LogTermsMonotonic
    /\ \E i \in Server, v \in Value: ClientRequest(i, v)
    => LogTermsMonotonic'
<1> SUFFICES ASSUME LogVarsTypeOK, ServerVarsTypeOK, LogTermBoundInv,
                    LogTermsMonotonic,
                    NEW i \in Server,
                    NEW v \in Value,
                    ClientRequest(i, v),
                    NEW server \in Server
             PROVE OrderedLogTerms(log'[server])
    BY DEF LogTermsMonotonic
<1>other. CASE server # i
    BY <1>other DEF ClientRequest, LogTermsMonotonic, LogVarsTypeOK
<1>same. CASE server = i
    <2>types. /\ log[i] \in Seq(LogEntry)
                /\ [term |-> currentTerm[i], value |-> v] \in LogEntry
        BY DEF LogVarsTypeOK, ServerVarsTypeOK, LogEntry
    <2>bound. \A index \in DOMAIN log[i]:
                  log[i][index].term <= currentTerm[i]
        BY DEF LogTermBoundInv
    <2>append. log'[server] = Append(log[i],
                  [term |-> currentTerm[i], value |-> v])
        BY <1>same DEF ClientRequest, LogVarsTypeOK
    <2> QED BY <2>types, <2>bound, <2>append,
        AppendPreservesLogTermsMonotonic DEF LogTermsMonotonic
<1> QED BY <1>other, <1>same

LEMMA HandleAppendEntriesRequestPreservesLogTermsMonotonic ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ LogTermsMonotonic
    /\ MessageTermsMonotonic
    /\ \E m \in messages:
           /\ m.mtype = AppendEntriesRequest
           /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
    => LogTermsMonotonic'
<1> SUFFICES ASSUME LogVarsTypeOK, MsgTypeOK, LogTermsMonotonic,
                    MessageTermsMonotonic,
                    NEW m \in messages,
                    NEW server \in Server,
                    m.mtype = AppendEntriesRequest,
                    HandleAppendEntriesRequest(m.mdest, m.msource, m)
             PROVE OrderedLogTerms(log'[server])
    BY DEF LogTermsMonotonic
<1>types. /\ log \in [Server -> Seq(LogEntry)]
            /\ m.mdest \in Server
            /\ m.mprevLogIndex \in Nat
            /\ m.mentries \in Seq(LogEntry)
    BY DEF LogVarsTypeOK, MsgTypeOK, Message, RequestVoteRequestMessage,
        RequestVoteResponseMessage, AppendEntriesRequestMessage,
        AppendEntriesResponseMessage
<1>unchanged. CASE log'[server] = log[server]
    BY <1>unchanged DEF LogTermsMonotonic
<1>changed. CASE log'[server] # log[server]
    <2> DEFINE retained == SubSeq(log[server], 1, m.mprevLogIndex)
    <2>replace. /\ m.mentries # << >>
                /\ m.mprevLogIndex <= Len(log[server])
                /\ (m.mprevLogIndex > 0 =>
                        log[server][m.mprevLogIndex].term = m.mprevLogTerm)
                /\ log'[server] = Append(retained, m.mentries[1])
        BY <1>types, <1>changed, SMT
        DEF HandleAppendEntriesRequest, retained
    <2>entry. m.mentries[1] \in LogEntry
        BY <1>types, <2>replace, EmptySeq, LenProperties, ElementOfSeq
    <2>prefix. /\ retained \in Seq(LogEntry)
               /\ DOMAIN retained = 1..m.mprevLogIndex
               /\ \A k \in DOMAIN retained: retained[k] = log[server][k]
        BY <1>types, <2>replace, SubSeqProperties, LenProperties, ElementOfSeq
        DEF retained
    <2>ordered. OrderedLogTerms(retained)
        BY <1>types, <2>replace, <2>prefix, LenProperties
        DEF LogTermsMonotonic, OrderedLogTerms
    <2>bound. \A k \in DOMAIN retained: retained[k].term <= m.mentries[1].term
        BY <1>types, <2>replace, <2>prefix, <2>entry,
            LenProperties, ElementOfSeq, NatLeqTransitive, SMT
        DEF LogTermsMonotonic, OrderedLogTerms, MessageTermsMonotonic, LogEntry
    <2> QED BY <2>replace, <2>entry, <2>prefix, <2>ordered, <2>bound,
        AppendPreservesLogTermsMonotonic
<1> QED BY <1>unchanged, <1>changed

LEMMA AppendEntriesFirstEntryShape ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    => \A i, j \in Server:
           AppendEntriesEntries(i, j) # << >>
           => /\ nextIndex[i][j] \in DOMAIN log[i]
              /\ AppendEntriesEntries(i, j)[1] = log[i][nextIndex[i][j]]
<1> SUFFICES ASSUME LogVarsTypeOK, LeaderVarsTypeOK,
                    NEW i \in Server, NEW j \in Server,
                    AppendEntriesEntries(i, j) # << >>
             PROVE /\ nextIndex[i][j] \in DOMAIN log[i]
                   /\ AppendEntriesEntries(i, j)[1] = log[i][nextIndex[i][j]]
    OBVIOUS
<1> DEFINE k == nextIndex[i][j]
           n == Len(log[i])
<1>types. /\ k \in Nat \ {0}
          /\ log[i] \in Seq(LogEntry)
          /\ n \in Nat
    BY LenProperties DEF LogVarsTypeOK, LeaderVarsTypeOK, k, n
<1>inLog. CASE k <= n
    <2>shape. /\ k \in DOMAIN log[i]
              /\ AppendEntriesEntries(i, j) = SubSeq(log[i], k, k)
        BY <1>types, <1>inLog, LenProperties DEF AppendEntriesEntries, AppendEntriesLastEntry, Min, k, n
    <2> QED BY <1>types, <2>shape, ElementOfSeq, SubSeqProperties DEF k, n
<1>pastEnd. CASE k > n
    <2>slice. AppendEntriesEntries(i, j) = SubSeq(log[i], k, n)
        BY <1>types, <1>pastEnd DEF AppendEntriesEntries, AppendEntriesLastEntry, Min, k, n
    <2> QED BY <1>types, <1>pastEnd, <2>slice, SubSeqProperties, EmptySeq DEF n
<1> QED BY <1>types, <1>inLog, <1>pastEnd

LEMMA AppendEntriesPreservesMessageTermsMonotonic ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ LogTermsMonotonic
    /\ MessageTermsMonotonic
    /\ \E i, j \in Server: AppendEntries(i, j)
    => MessageTermsMonotonic'
<1> SUFFICES ASSUME LogVarsTypeOK, LeaderVarsTypeOK,
                    LogTermsMonotonic, MessageTermsMonotonic,
                    NEW i \in Server, NEW j \in Server,
                    AppendEntries(i, j),
                    NEW m \in messages', m.mtype = AppendEntriesRequest,
                    m.mprevLogIndex > 0, m.mentries # << >>
             PROVE m.mprevLogTerm <= m.mentries[1].term
    BY DEF MessageTermsMonotonic
<1>old. CASE m \in messages
    BY <1>old DEF MessageTermsMonotonic
<1>new. CASE m \notin messages
    <2>sent. m = AppendEntriesMessage(i, j)
        BY <1>new DEF AppendEntries, Send, WithMessage, WithMessages
    <2>snapshot. /\ nextIndex[i][j] \in DOMAIN log[i]
                 /\ AppendEntriesEntries(i, j)[1] = log[i][nextIndex[i][j]]
        BY <2>sent, AppendEntriesFirstEntryShape DEF AppendEntriesMessage
    <2>indexes. /\ nextIndex[i][j] - 1 \in DOMAIN log[i]
                /\ nextIndex[i][j] - 1 <= nextIndex[i][j]
                /\ nextIndex[i][j] - 1 > 0
        BY <2>sent, <2>snapshot, LenProperties
        DEF LogVarsTypeOK, LeaderVarsTypeOK, AppendEntriesMessage
    <2>ordered. log[i][nextIndex[i][j] - 1].term <= log[i][nextIndex[i][j]].term
        BY <2>snapshot, <2>indexes DEF LogTermsMonotonic, OrderedLogTerms
    <2> QED BY <2>sent, <2>snapshot, <2>indexes, <2>ordered
        DEF AppendEntriesMessage, AppendEntriesPrevLogTerm
<1> QED BY <1>old, <1>new

THEOREM LogTermsMonotonicNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LogTermBoundInv
    /\ LogTermsMonotonic
    /\ MessageTermsMonotonic
    /\ [Next]_vars
    => LogTermsMonotonic'
BY ClientRequestPreservesLogTermsMonotonic, HandleAppendEntriesRequestPreservesLogTermsMonotonic
DEF Next, vars, Restart, Timeout, BecomeLeader, AdvanceCommitIndex,
    AppendEntries, LeaderStepDown, Receive, UpdateTerm, HandleMsg,
    HandleRequestVoteRequest, HandleRequestVoteResponse,
    HandleAppendEntriesResponse, LogTermsMonotonic

THEOREM MessageTermsMonotonicNext ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ LogTermsMonotonic
    /\ MessageTermsMonotonic
    /\ [Next]_vars
    => MessageTermsMonotonic'
BY AppendEntriesPreservesMessageTermsMonotonic 
DEF Next, vars, Restart, BecomeLeader, ClientRequest, AdvanceCommitIndex, LeaderStepDown,
    Timeout, Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
    HandleRequestVoteResponse, HandleAppendEntriesRequest,
    HandleAppendEntriesResponse, Send, WithMessage, WithMessages,
    RequestVoteRequests, MessageTermsMonotonic

=====================================================================
