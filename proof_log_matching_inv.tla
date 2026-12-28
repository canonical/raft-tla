------------------ MODULE proof_log_matching_inv --------------------
\* proof_log_matching_inv.tla © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0.

EXTENDS proof_electionsafety
LOCAL INSTANCE NaturalsInduction

\* Independent log matching over the original Raft transitions.
\* Historical entry edges use existing messages; no additional state.

LogMatchingPrefixInv ==
    \A i, j \in Server:
        \A n \in (DOMAIN log[i]) \cap (DOMAIN log[j]):
            log[i][n].term = log[j][n].term =>
                IsPrefix(SubSeq(log[i], 1, n), log[j])

AppendRequests == {m \in messages: m.mtype = AppendEntriesRequest}

LogEntryEdge(entries, index) ==
    [index |-> index, term |-> entries[index].term,
     previous |-> IF index = 1 THEN 0 ELSE entries[index - 1].term,
     entry |-> entries[index]]

RequestEntryEdge(request, offset) ==
    [index |-> request.mprevLogIndex + offset,
     term |-> request.mentries[offset].term,
     previous |-> IF offset = 1 THEN request.mprevLogTerm
                  ELSE request.mentries[offset - 1].term,
     entry |-> request.mentries[offset]]

HistoricalEntryEdges ==
    (UNION { {LogEntryEdge(log[server], index): index \in DOMAIN log[server]}:
              server \in Server })
    \cup (UNION { {RequestEntryEdge(request, offset): offset \in DOMAIN request.mentries}:
                  request \in AppendRequests })

EntryEdgeConsistency ==
    \A left, right \in HistoricalEntryEdges:
        left.index = right.index /\ left.term = right.term
        => /\ left.entry = right.entry /\ left.previous = right.previous

AppendRequestRootTerm ==
    \A m \in AppendRequests: m.mprevLogIndex = 0 => m.mprevLogTerm = 0

ActiveLeaderFreshHistoricalKeyInv ==
    \A leader \in Server, edge \in HistoricalEntryEdges:
        state[leader] = Leader =>
            ~(edge.index = Len(log[leader]) + 1 /\ edge.term = currentTerm[leader])

-----------------------------------------------------------------------------

LEMMA NextNewAppendRequestShape ==
    [Next]_vars =>
        \A m \in messages' \ messages:
            m.mtype = AppendEntriesRequest =>
                /\ AppendEntries(m.msource, m.mdest)
                /\ m = AppendEntriesMessage(m.msource, m.mdest)
<1> SUFFICES ASSUME [Next]_vars,
                    NEW m \in messages' \ messages,
                    m.mtype = AppendEntriesRequest
             PROVE /\ AppendEntries(m.msource, m.mdest)
                   /\ m = AppendEntriesMessage(m.msource, m.mdest)
    OBVIOUS
<1>1. CASE AppendEntries(m.msource, m.mdest)
    BY <1>1 DEF AppendEntries, Send, WithMessage, WithMessages
<1>2. CASE \E i \in Server: Timeout(i)
    BY <1>2, MessageTypesDistinct DEF Timeout, RequestVoteRequests, WithMessages
<1>3. CASE \E request \in messages: Receive(request)
    BY <1>3, MessageTypesDistinct
       DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
           HandleRequestVoteResponse, HandleAppendEntriesRequest,
           HandleAppendEntriesResponse, Send, WithMessage, WithMessages
<1> QED BY <1>1, <1>2, <1>3
    DEF Next, vars, Restart, BecomeLeader, ClientRequest,
        AdvanceCommitIndex, LeaderStepDown, AppendEntries, AppendEntriesMessage,
        Send, WithMessage, WithMessages

LEMMA HandleAppendEntriesRequestLogPrefixShape ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    => \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        /\ m.mprevLogIndex <= Len(log[m.mdest])
        => SubSeq(log'[m.mdest], 1, m.mprevLogIndex)
                = SubSeq(log[m.mdest], 1, m.mprevLogIndex)
<1> SUFFICES ASSUME NEW m \in messages,
                    LogVarsTypeOK, MsgTypeOK, m.mtype = AppendEntriesRequest,
                    HandleAppendEntriesRequest(m.mdest, m.msource, m),
                    m.mprevLogIndex <= Len(log[m.mdest])
             PROVE SubSeq(log'[m.mdest], 1, m.mprevLogIndex)
                       = SubSeq(log[m.mdest], 1, m.mprevLogIndex)
    OBVIOUS
<1> DEFINE recipient == m.mdest
<1>1. recipient \in Server /\ log \in [Server -> Seq(LogEntry)] /\
       m.mprevLogIndex \in Nat /\ m.mentries \in Seq(LogEntry)
    BY MessageFieldsTypeOK DEF LogVarsTypeOK, MsgTypeOK, recipient
<1>2. CASE log' = log
    BY <1>2
<1>3. CASE log' # log
    <2>1. m.mentries # << >> /\
           log'[recipient] = Append(SubSeq(log[recipient], 1, m.mprevLogIndex), m.mentries[1])
        BY <1>1, <1>3 DEF HandleAppendEntriesRequest, recipient
    <2>2. m.mentries[1] \in LogEntry
        BY <1>1, <2>1, LenProperties, EmptySeq, ElementOfSeq
    <2>prefix. /\ SubSeq(log[recipient], 1, m.mprevLogIndex) \in Seq(LogEntry)
                /\ Len(SubSeq(log[recipient], 1, m.mprevLogIndex)) = m.mprevLogIndex
        BY <1>1, SequencePrefixTake, LenProperties
    <2> QED BY <2>1, <2>2, <2>prefix, RemoveAppendedEntry, AppendProperties DEF recipient
<1> QED BY <1>2, <1>3

LEMMA HandleAppendEntriesRequestChangedLogShape ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    => \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        /\ log' # log
        => /\ m.mprevLogIndex \in 0..Len(log[m.mdest])
           /\ m.mentries # << >>
           /\ m.mentries[1] \in LogEntry
           /\ Len(log'[m.mdest]) = m.mprevLogIndex + 1
           /\ log'[m.mdest][m.mprevLogIndex + 1] = m.mentries[1]
           /\ m.mprevLogIndex > 0 => log[m.mdest][m.mprevLogIndex].term = m.mprevLogTerm
<1> SUFFICES ASSUME NEW m \in messages, LogVarsTypeOK, MsgTypeOK,
                    m.mtype = AppendEntriesRequest,
                    HandleAppendEntriesRequest(m.mdest, m.msource, m), log' # log
             PROVE /\ m.mprevLogIndex \in 0..Len(log[m.mdest])
                   /\ m.mentries # << >>
                   /\ m.mentries[1] \in LogEntry
                   /\ Len(log'[m.mdest]) = m.mprevLogIndex + 1
                   /\ log'[m.mdest][m.mprevLogIndex + 1] = m.mentries[1]
                   /\ m.mprevLogIndex > 0 => log[m.mdest][m.mprevLogIndex].term = m.mprevLogTerm
    OBVIOUS
<1>1. /\ log \in [Server -> Seq(LogEntry)]
      /\ m.mprevLogIndex \in Nat
      /\ m.mentries \in Seq(LogEntry)
      /\ m.mdest \in Server
    BY MessageFieldsTypeOK DEF LogVarsTypeOK, MsgTypeOK
<1>2. /\ m.mprevLogIndex \in 0..Len(log[m.mdest])
      /\ m.mentries # << >>
      /\ log'[m.mdest] = Append(SubSeq(log[m.mdest], 1, m.mprevLogIndex), m.mentries[1])
    BY <1>1 DEF HandleAppendEntriesRequest
<1>3. m.mentries[1] \in LogEntry
    BY <1>1, <1>2, ElementOfSeq
<1>4. SubSeq(log[m.mdest], 1, m.mprevLogIndex) \in Seq(LogEntry) /\
       Len(SubSeq(log[m.mdest], 1, m.mprevLogIndex)) = m.mprevLogIndex
    BY <1>1, <1>2, SequencePrefixTake
<1>5. Len(log'[m.mdest]) = m.mprevLogIndex + 1
    BY <1>2, <1>3, <1>4, AppendProperties
<1> QED BY <1>2, <1>3, <1>5 DEF HandleAppendEntriesRequest

LEMMA EntryEdgeConsistencyImpliesLogMatching ==
    /\ LogVarsTypeOK
    /\ EntryEdgeConsistency
    => LogMatchingInv
<1> SUFFICES ASSUME LogVarsTypeOK, EntryEdgeConsistency,
                    NEW i \in Server, NEW j \in Server,
                    NEW n \in Nat,
                    n \in (1..Len(log[i])) \cap (1..Len(log[j])),
                    log[i][n].term = log[j][n].term
             PROVE SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
    BY DEF LogMatchingInv
<1> DEFINE left == log[i]
           right == log[j]
           P(k) == (k = 0 \/ /\ k \in (DOMAIN left) \cap (DOMAIN right)
                             /\ left[k].term = right[k].term)
                   => SubSeq(left, 1, k) = SubSeq(right, 1, k)
<1>types. /\ left \in Seq(LogEntry) /\ right \in Seq(LogEntry)
          /\ Len(left) \in Nat /\ Len(right) \in Nat
          /\ DOMAIN left = 1..Len(left) /\ DOMAIN right = 1..Len(right)
    BY LenProperties DEF LogVarsTypeOK, left, right
<1>base. P(0)
    BY <1>types, SubSeqProperties, EmptySeq DEF P
<1>step. \A k \in Nat: P(k) => P(k + 1)
    <2> SUFFICES ASSUME NEW k \in Nat, P(k),
                        k + 1 \in (DOMAIN left) \cap (DOMAIN right),
                        left[k + 1].term = right[k + 1].term
                 PROVE SubSeq(left, 1, k + 1) = SubSeq(right, 1, k + 1)
        BY SMT DEF P
    <2>edges. /\ LogEntryEdge(left, k + 1) \in HistoricalEntryEdges
              /\ LogEntryEdge(right, k + 1) \in HistoricalEntryEdges
        BY DEF HistoricalEntryEdges, left, right
    <2>boundary. /\ left[k + 1] = right[k + 1]
                 /\ k > 0 => left[k].term = right[k].term
        BY <2>edges DEF EntryEdgeConsistency, LogEntryEdge
    <2>prefix. SubSeq(left, 1, k) = SubSeq(right, 1, k)
        BY <1>types, <2>boundary, SMT DEF P
    <2> QED BY <1>types, <2>prefix, <2>boundary, SequencePrefixSuccessor
<1> HIDE DEF P
<1>prefixes. \A k \in Nat: P(k)
    BY <1>base, <1>step, NatInduction, Isa
<1> QED BY <1>types, <1>prefixes DEF P, left, right

THEOREM EntryEdgeConsistencyInit == Init => EntryEdgeConsistency
    BY DEF Init, InitLogVars, EntryEdgeConsistency, HistoricalEntryEdges, AppendRequests

LEMMA EntryEdgeConsistencySubset ==
    /\ EntryEdgeConsistency
    /\ HistoricalEntryEdges' \subseteq HistoricalEntryEdges
    => EntryEdgeConsistency'
    BY DEF EntryEdgeConsistency

LEMMA ActiveLeaderTermIndexImpliesActiveLeaderFreshHistoricalKey ==
    /\ LogVarsTypeOK
    /\ ActiveLeaderTermIndexInv
    /\ LogElectionInv
    /\ MessageElectionInv
    => ActiveLeaderFreshHistoricalKeyInv
<1> SUFFICES ASSUME LogVarsTypeOK, ActiveLeaderTermIndexInv, LogElectionInv, MessageElectionInv,
                    NEW leader \in Server, NEW edge \in HistoricalEntryEdges,
                    state[leader] = Leader,
                    edge.index = Len(log[leader]) + 1, edge.term = currentTerm[leader]
             PROVE FALSE
    BY DEF ActiveLeaderFreshHistoricalKeyInv
<1>owner. \E owner \in Server: TermOwner(owner, edge.term, edge.index)
    BY DEF HistoricalEntryEdges, AppendRequests, LogEntryEdge, RequestEntryEdge,
        LogElectionInv, MessageElectionInv
<1>atIndex. LogHasTermAt(leader, edge.term, edge.index)
    BY ONLY <1>owner, ActiveLeaderTermIndexInv,
        leader \in Server, state[leader] = Leader, edge.term = currentTerm[leader]
    DEF ActiveLeaderTermIndexInv
<1>domain. DOMAIN log[leader] = 1..Len(log[leader]) /\ Len(log[leader]) \in Nat
    BY ONLY LogVarsTypeOK, leader \in Server, LenProperties DEF LogVarsTypeOK
<1> QED BY ONLY <1>atIndex, <1>domain, edge.index = Len(log[leader]) + 1, SMT
    DEF LogHasTermAt

LEMMA AppendRetainsLogEntryEdge ==
    \A entries \in Seq(LogEntry), entry \in LogEntry:
        \A index \in DOMAIN entries:
            LogEntryEdge(Append(entries, entry), index) = LogEntryEdge(entries, index)
<1> SUFFICES ASSUME NEW entries \in Seq(LogEntry), NEW entry \in LogEntry,
                    NEW index \in DOMAIN entries
             PROVE LogEntryEdge(Append(entries, entry), index)
                     = LogEntryEdge(entries, index)
    OBVIOUS
<1>1. index \in 1..Len(entries) /\ Len(entries) \in Nat
    BY LenProperties
<1>2. Append(entries, entry)[index] = entries[index]
    BY <1>1, AppendProperties
<1>3. CASE index = 1
    BY <1>2, <1>3 DEF LogEntryEdge
<1>4. CASE index # 1
    <2>1. index - 1 \in 1..Len(entries)
        BY <1>1, <1>4
    <2>2. Append(entries, entry)[index - 1] = entries[index - 1]
        BY <2>1, AppendProperties
    <2> QED BY <1>2, <2>2 DEF LogEntryEdge
<1> QED BY <1>3, <1>4

LEMMA ClientRequestHistoricalEntryEdgesShape ==
    /\ LogVarsTypeOK
    /\ ServerVarsTypeOK
    => \A i \in Server, v \in Value: ClientRequest(i, v)
        => HistoricalEntryEdges' = HistoricalEntryEdges \cup
             {LogEntryEdge(log'[i], Len(log[i]) + 1)}
<1> SUFFICES ASSUME NEW i \in Server, NEW v \in Value,
                    LogVarsTypeOK, ServerVarsTypeOK, ClientRequest(i, v)
             PROVE HistoricalEntryEdges' = HistoricalEntryEdges \cup
                     {LogEntryEdge(log'[i], Len(log[i]) + 1)}
    OBVIOUS
<1> DEFINE fresh == LogEntryEdge(log'[i], Len(log[i]) + 1)
<1>0. log \in [Server -> Seq(LogEntry)] /\ currentTerm \in [Server -> Nat] /\
       [term |-> currentTerm[i], value |-> v] \in LogEntry
    BY DEF LogVarsTypeOK, ServerVarsTypeOK, LogEntry
<1>1. log'[i] = Append(log[i], [term |-> currentTerm[i], value |-> v]) /\
       (\A server \in Server: server # i => log'[server] = log[server]) /\
       AppendRequests' = AppendRequests
    BY <1>0 DEF ClientRequest, AppendRequests
<1>2. DOMAIN log'[i] = 1..(Len(log[i]) + 1) /\
       DOMAIN log[i] = 1..Len(log[i]) /\ Len(log[i]) \in Nat
    BY <1>0, <1>1, AppendProperties, LenProperties
<1>3. \A index \in DOMAIN log[i]:
          LogEntryEdge(log'[i], index) = LogEntryEdge(log[i], index)
    BY <1>0, <1>1, AppendRetainsLogEntryEdge
<1>domain. DOMAIN log'[i] = DOMAIN log[i] \cup {Len(log[i]) + 1}
    BY <1>2, SMT
<1> DEFINE oldEdges(s) == {LogEntryEdge(log[s], k): k \in DOMAIN log[s]}
           newEdges(s) == {LogEntryEdge(log'[s], k): k \in DOMAIN log'[s]}
<1>tail. newEdges(i) = oldEdges(i) \cup {fresh}
    BY <1>3, <1>domain, SMT DEF newEdges, oldEdges, fresh
<1>others. \A s \in Server \ {i}: newEdges(s) = oldEdges(s)
    BY <1>1, SMT DEF newEdges, oldEdges
<1>logs. UNION {newEdges(s): s \in Server} =
          (UNION {oldEdges(s): s \in Server}) \cup {fresh}
    BY <1>tail, <1>others, SMT
<1> QED BY <1>1, <1>logs, SMT DEF HistoricalEntryEdges, newEdges, oldEdges

LEMMA ClientRequestPreservesEntryEdgeConsistency ==
    /\ LogVarsTypeOK
    /\ ServerVarsTypeOK
    /\ ActiveLeaderFreshHistoricalKeyInv
    /\ EntryEdgeConsistency
    /\ \E i \in Server, v \in Value: ClientRequest(i, v)
    => EntryEdgeConsistency'
<1> SUFFICES ASSUME LogVarsTypeOK, ServerVarsTypeOK, ActiveLeaderFreshHistoricalKeyInv,
                    EntryEdgeConsistency, NEW i \in Server, NEW v \in Value,
                    ClientRequest(i, v),
                    NEW left \in HistoricalEntryEdges',
                    NEW right \in HistoricalEntryEdges',
                    left.index = right.index, left.term = right.term
             PROVE left.entry = right.entry /\ left.previous = right.previous
    BY DEF EntryEdgeConsistency
<1> DEFINE fresh == LogEntryEdge(log'[i], Len(log[i]) + 1)
<1>0. log[i] \in Seq(LogEntry) /\ currentTerm[i] \in Nat /\
       [term |-> currentTerm[i], value |-> v] \in LogEntry /\
       state[i] = Leader /\
       log'[i] = Append(log[i], [term |-> currentTerm[i], value |-> v])
    BY DEF LogVarsTypeOK, ServerVarsTypeOK, LogEntry, ClientRequest
<1>1. HistoricalEntryEdges' = HistoricalEntryEdges \cup {fresh}
    BY ClientRequestHistoricalEntryEdgesShape DEF fresh
<1>2. fresh.index = Len(log[i]) + 1 /\ fresh.term = currentTerm[i]
    BY <1>0, AppendProperties DEF fresh, LogEntryEdge
<1>freshKey. \A edge \in HistoricalEntryEdges:
                 ~(edge.index = fresh.index /\ edge.term = fresh.term)
    BY <1>0, <1>2 DEF ActiveLeaderFreshHistoricalKeyInv
<1> QED BY <1>1, <1>freshKey DEF EntryEdgeConsistency

LEMMA AppendEntriesPayloadOffsetShape ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    => \A i, j \in Server: \A offset \in DOMAIN AppendEntriesEntries(i, j):
            /\ offset = 1
            /\ nextIndex[i][j] \in DOMAIN log[i]
            /\ AppendEntriesEntries(i, j)[offset] = log[i][nextIndex[i][j]]
<1> SUFFICES ASSUME LogVarsTypeOK, LeaderVarsTypeOK,
                    NEW i \in Server, NEW j \in Server,
                    NEW offset \in DOMAIN AppendEntriesEntries(i, j)
             PROVE /\ offset = 1
                   /\ nextIndex[i][j] \in DOMAIN log[i]
                   /\ AppendEntriesEntries(i, j)[offset] = log[i][nextIndex[i][j]]
    OBVIOUS
<1> DEFINE k == nextIndex[i][j]
           n == Len(log[i])
<1>types. /\ k \in Nat \ {0} /\ log[i] \in Seq(LogEntry) /\ n \in Nat
    BY LenProperties DEF LogVarsTypeOK, LeaderVarsTypeOK, k, n
<1>inLog. CASE k <= n
    <2>index. k \in DOMAIN log[i]
        BY <1>types, <1>inLog, LenProperties DEF n
    <2>slice. AppendEntriesEntries(i, j) = SubSeq(log[i], k, k)
        BY <1>types, <1>inLog DEF AppendEntriesEntries, AppendEntriesLastEntry, Min, k, n
    <2> QED BY <1>types, <2>index, <2>slice, ElementOfSeq, SubSeqProperties,
        LenProperties DEF k, n
<1>pastEnd. CASE k > n
    <2>slice. AppendEntriesEntries(i, j) = SubSeq(log[i], k, n)
        BY <1>types, <1>pastEnd DEF AppendEntriesEntries, AppendEntriesLastEntry, Min, k, n
    <2> QED BY <1>types, <1>pastEnd, <2>slice, SubSeqProperties, EmptySeq, LenProperties DEF n
<1> QED BY <1>types, <1>inLog, <1>pastEnd

LEMMA AppendEntriesHistoricalEntryEdgesShape ==
    /\ LogVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ \E i, j \in Server: AppendEntries(i, j)
    => HistoricalEntryEdges' \subseteq HistoricalEntryEdges
<1> SUFFICES ASSUME LogVarsTypeOK, LeaderVarsTypeOK,
                    NEW i \in Server, NEW j \in Server, AppendEntries(i, j)
             PROVE HistoricalEntryEdges' \subseteq HistoricalEntryEdges
    OBVIOUS
<1>1. log' = log /\ state[i] = Leader /\
       messages' = messages \cup {AppendEntriesMessage(i, j)} /\
       AppendRequests' = AppendRequests \cup {AppendEntriesMessage(i, j)}
    BY DEF AppendEntries, Send, WithMessage, WithMessages,
           AppendRequests, AppendEntriesMessage
<1>2. \A server \in Server: \A index \in DOMAIN log'[server]:
        LogEntryEdge(log'[server], index) \in HistoricalEntryEdges
    BY <1>1 DEF HistoricalEntryEdges
<1>3. \A request \in AppendRequests':
        \A offset \in DOMAIN request.mentries:
            RequestEntryEdge(request, offset) \in HistoricalEntryEdges
    <2> SUFFICES ASSUME NEW request \in AppendRequests',
                        NEW offset \in DOMAIN request.mentries
                 PROVE RequestEntryEdge(request, offset) \in HistoricalEntryEdges
        OBVIOUS
    <2>1. CASE request \in AppendRequests
        BY <2>1 DEF HistoricalEntryEdges
    <2>2. CASE request = AppendEntriesMessage(i, j)
        <3>payload. /\ offset = 1
                    /\ nextIndex[i][j] \in DOMAIN log[i]
                    /\ request.mentries[offset] = log[i][nextIndex[i][j]]
            BY <2>2, AppendEntriesPayloadOffsetShape DEF AppendEntriesMessage
        <3>index. request.mprevLogIndex + offset = nextIndex[i][j]
            BY <2>2, <3>payload, SMT DEF LeaderVarsTypeOK, AppendEntriesMessage
        <3>positive. nextIndex[i][j] \in Nat \ {0}
            BY ONLY LeaderVarsTypeOK, i \in Server, j \in Server DEF LeaderVarsTypeOK
        <3>previous. request.mprevLogTerm =
            IF nextIndex[i][j] = 1 THEN 0 ELSE log[i][nextIndex[i][j] - 1].term
            BY ONLY <2>2, <3>positive, SMT
            DEF AppendEntriesMessage, AppendEntriesPrevLogTerm
        <3>edge. RequestEntryEdge(request, offset) = LogEntryEdge(log[i], nextIndex[i][j])
            BY ONLY <3>payload, <3>index, <3>previous
            DEF RequestEntryEdge, LogEntryEdge
        <3> QED BY <3>payload, <3>edge DEF HistoricalEntryEdges
    <2> QED BY <1>1, <2>1, <2>2
<1> QED BY <1>2, <1>3 DEF HistoricalEntryEdges

THEOREM AppendRequestRootTermInit == Init => AppendRequestRootTerm
    BY DEF Init, AppendRequests, AppendRequestRootTerm

THEOREM AppendRequestRootTermNext ==
    /\ AppendRequestRootTerm
    /\ [Next]_vars
    => AppendRequestRootTerm'
<1> SUFFICES ASSUME AppendRequestRootTerm, [Next]_vars,
                    NEW m \in AppendRequests', m.mprevLogIndex = 0
             PROVE m.mprevLogTerm = 0
    BY DEF AppendRequestRootTerm
<1>1. CASE m \in messages
    BY <1>1 DEF AppendRequests, AppendRequestRootTerm
<1>2. CASE m \notin messages
    BY <1>2, NextNewAppendRequestShape
       DEF AppendRequests, AppendEntriesMessage, AppendEntriesPrevLogTerm
<1> QED BY <1>1, <1>2

LEMMA HandleAppendEntriesRequestLogEntryEdgesShape ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ AppendRequestRootTerm
    => \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        => \A server \in Server: \A index \in DOMAIN log'[server]:
            LogEntryEdge(log'[server], index) \in HistoricalEntryEdges
<1> SUFFICES ASSUME NEW m \in messages,
                    LogVarsTypeOK, MsgTypeOK, AppendRequestRootTerm, m.mtype = AppendEntriesRequest,
                    HandleAppendEntriesRequest(m.mdest, m.msource, m), NEW server \in Server,
                    NEW index \in DOMAIN log'[server]
             PROVE LogEntryEdge(log'[server], index) \in HistoricalEntryEdges
    OBVIOUS
<1> DEFINE i == m.mdest
           j == m.msource
<1>endpoints. i \in Server /\ j \in Server
    BY MessageFieldsTypeOK DEF MsgTypeOK, i, j
<1>receive. HandleAppendEntriesRequest(i, j, m)
    BY DEF i, j
<1>0. log \in [Server -> Seq(LogEntry)] /\ m.mprevLogIndex \in Nat /\
       m.mentries \in Seq(LogEntry) /\ m \in AppendRequests
    BY MessageFieldsTypeOK DEF LogVarsTypeOK, MsgTypeOK, AppendRequests
<1>1. CASE log' = log
    BY <1>1 DEF HistoricalEntryEdges
<1>2. CASE server # i
    <2>1. log'[server] = log[server]
        BY <1>0, <1>2 DEF HandleAppendEntriesRequest
    <2> QED BY <2>1 DEF HistoricalEntryEdges
<1>3. CASE log' # log /\ server = i
    <2>shape. m.mprevLogIndex \in 0..Len(log[i]) /\ m.mentries # << >> /\
              m.mentries[1] \in LogEntry /\ Len(log'[i]) = m.mprevLogIndex + 1
        BY <1>3, <1>receive, <1>endpoints, HandleAppendEntriesRequestChangedLogShape
    <2>seq. SubSeq(log[i], 1, m.mprevLogIndex) \in Seq(LogEntry)
        BY <1>0, <1>endpoints, <2>shape, SubSeqTypeOK
    <2>post. log'[i] = Append(SubSeq(log[i], 1, m.mprevLogIndex), m.mentries[1])
        BY <1>0, <1>3 DEF HandleAppendEntriesRequest
    <2>typed. log'[i] \in Seq(LogEntry) /\ Len(log'[i]) \in Nat /\
              DOMAIN log'[i] = 1..Len(log'[i]) /\ DOMAIN m.mentries = 1..Len(m.mentries) /\
              Len(m.mentries) \in Nat
        BY <1>0, <2>shape, <2>seq, <2>post, AppendProperties, LenProperties
    <2>0. m.mprevLogIndex \in 0..Len(log[i]) /\ m.mentries # << >> /\
           Len(log'[i]) = m.mprevLogIndex + 1 /\
           DOMAIN log'[i] = 1..(m.mprevLogIndex + 1) /\ 1 \in DOMAIN m.mentries /\ index \in Nat
        BY <1>0, <1>3, <2>shape, <2>typed, EmptySeq
    <2>retained. SubSeq(log'[i], 1, m.mprevLogIndex) = SubSeq(log[i], 1, m.mprevLogIndex)
        BY <2>shape, HandleAppendEntriesRequestLogPrefixShape
    <2>entries. \A k \in 1..m.mprevLogIndex: log'[i][k] = log[i][k]
        <3> SUFFICES ASSUME NEW k \in 1..m.mprevLogIndex PROVE log'[i][k] = log[i][k]
            OBVIOUS
        <3>bounds. /\ k \in Nat /\ m.mprevLogIndex \in Nat
                   /\ m.mprevLogIndex <= Len(log[i]) /\ m.mprevLogIndex <= Len(log'[i])
            BY ONLY <1>0, <2>shape, SMT
        <3> QED BY ONLY <1>0, <1>endpoints, <2>typed, <2>retained, <3>bounds,
            k \in 1..m.mprevLogIndex, EqualSequencePrefixesEntryEqual
    <2>1. CASE index <= m.mprevLogIndex
        <3>1. index \in DOMAIN log[i] /\ log'[i][index] = log[i][index]
            BY ONLY <1>0, <1>3, <2>0, <2>1, <2>entries,
                index \in DOMAIN log'[server], LenProperties, SMT
        <3>2. index > 1 => log'[i][index - 1] = log[i][index - 1]
            BY ONLY <2>0, <2>1, <2>entries, <1>3,
                index \in DOMAIN log'[server], SMT
        <3>3. LogEntryEdge(log'[server], index) = LogEntryEdge(log[i], index)
            BY <1>3, <2>0, <3>1, <3>2 DEF LogEntryEdge
        <3> QED BY <1>endpoints, <3>1, <3>3 DEF HistoricalEntryEdges
    <2>2. CASE index > m.mprevLogIndex
        <3>1. /\ index = m.mprevLogIndex + 1
              /\ log'[i][index] = m.mentries[1]
              /\ m.mprevLogIndex > 0 => log[i][m.mprevLogIndex].term = m.mprevLogTerm
            BY <1>3, <1>receive, <1>endpoints, <2>0, <2>2, HandleAppendEntriesRequestChangedLogShape
        <3>2. m.mprevLogIndex > 0 =>
                log'[i][index - 1].term = m.mprevLogTerm
            BY ONLY <1>0, <3>1, <2>entries, SMT
        <3>3. m.mprevLogIndex = 0 => m.mprevLogTerm = 0
            BY <1>0 DEF AppendRequestRootTerm
        <3>4. LogEntryEdge(log'[server], index) = RequestEntryEdge(m, 1)
            BY <1>0, <1>3, <3>1, <3>2, <3>3 DEF LogEntryEdge, RequestEntryEdge
        <3> QED BY <1>0, <2>0, <3>4 DEF HistoricalEntryEdges
    <2> QED BY <2>0, <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3

LEMMA HandleAppendEntriesRequestAppendRequestsShape ==
    \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        => AppendRequests' = AppendRequests
    BY MessageTypesDistinct DEF HandleAppendEntriesRequest, Send, WithMessage, WithMessages, AppendRequests

LEMMA HandleAppendEntriesRequestHistoricalEntryEdgesShape ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ AppendRequestRootTerm
    => \A m \in messages:
        /\ m.mtype = AppendEntriesRequest
        /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        => HistoricalEntryEdges' \subseteq HistoricalEntryEdges
    BY HandleAppendEntriesRequestLogEntryEdgesShape, HandleAppendEntriesRequestAppendRequestsShape
    DEF HistoricalEntryEdges

LEMMA NextLogChangeShape ==
    [Next]_vars =>
        \/ (\E leader \in Server, value \in Value: ClientRequest(leader, value))
        \/ (\E m \in messages:
                m.mtype = AppendEntriesRequest /\
                HandleAppendEntriesRequest(m.mdest, m.msource, m))
        \/ log' = log
<1> SUFFICES ASSUME [Next]_vars, log' # log,
                    ~(\E leader \in Server, value \in Value: ClientRequest(leader, value))
             PROVE \E m \in messages:
                 m.mtype = AppendEntriesRequest /\
                 HandleAppendEntriesRequest(m.mdest, m.msource, m)
    OBVIOUS
<1>receive. \E m \in messages: Receive(m)
    BY DEF Next, vars, Restart, Timeout, BecomeLeader,
           AdvanceCommitIndex, AppendEntries, LeaderStepDown
<1> PICK m \in messages: Receive(m) BY <1>receive
<1>append. m.mtype = AppendEntriesRequest /\
           HandleAppendEntriesRequest(m.mdest, m.msource, m)
    BY DEF Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
           HandleRequestVoteResponse, HandleAppendEntriesResponse
<1> QED BY <1>append

LEMMA NextOtherHistoricalEntryEdgesShape ==
    /\ ~(\E i \in Server, v \in Value: ClientRequest(i, v))
    /\ ~(\E i, j \in Server: AppendEntries(i, j))
    /\ ~(\E m \in messages:
            m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m))
    /\ [Next]_vars
    => HistoricalEntryEdges' \subseteq HistoricalEntryEdges
<1> SUFFICES ASSUME [Next]_vars,
                    ~(\E i \in Server, v \in Value: ClientRequest(i, v)),
                    ~(\E i, j \in Server: AppendEntries(i, j)),
                    ~(\E m \in messages:
                        m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m))
             PROVE HistoricalEntryEdges' \subseteq HistoricalEntryEdges
    OBVIOUS
<1>1. log' = log
    BY NextLogChangeShape
<1>2. AppendRequests' \subseteq AppendRequests
    BY ONLY [Next]_vars, ~(\E i, j \in Server: AppendEntries(i, j)), MessageTypesDistinct
       DEF AppendRequests, Next, vars, Restart, Timeout, RequestVoteRequests,
           BecomeLeader, ClientRequest, AdvanceCommitIndex, LeaderStepDown,
           Receive, UpdateTerm, HandleMsg, HandleRequestVoteRequest,
           HandleRequestVoteResponse, HandleAppendEntriesRequest,
           HandleAppendEntriesResponse, Send, WithMessage, WithMessages
<1> QED BY <1>1, <1>2 DEF HistoricalEntryEdges

THEOREM EntryEdgeConsistencyNext ==
    /\ LogVarsTypeOK
    /\ MsgTypeOK
    /\ ServerVarsTypeOK
    /\ LeaderVarsTypeOK
    /\ AppendRequestRootTerm
    /\ ActiveLeaderFreshHistoricalKeyInv
    /\ EntryEdgeConsistency
    /\ [Next]_vars
    => EntryEdgeConsistency'
<1>1. CASE \E i \in Server, v \in Value: ClientRequest(i, v)
    BY <1>1, ClientRequestPreservesEntryEdgeConsistency
<1>2. CASE \E i, j \in Server: AppendEntries(i, j)
    BY <1>2, AppendEntriesHistoricalEntryEdgesShape, EntryEdgeConsistencySubset
<1>3. CASE \E m \in messages:
            m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
    BY <1>3, HandleAppendEntriesRequestHistoricalEntryEdgesShape, EntryEdgeConsistencySubset
<1> QED BY <1>1, <1>2, <1>3, NextOtherHistoricalEntryEdgesShape, EntryEdgeConsistencySubset

-----------------------------------------------------------------------------

THEOREM ActiveLeaderFreshHistoricalKeyInvariant == Spec => []ActiveLeaderFreshHistoricalKeyInv
BY LogVarsTypeOKInvariant, LogElectionInvariant, MessageElectionInvariant,
    ActiveLeaderTermIndexInvariant, ActiveLeaderTermIndexImpliesActiveLeaderFreshHistoricalKey, PTL

THEOREM AppendRequestRootTermInvariant == Spec => []AppendRequestRootTerm
    BY AppendRequestRootTermInit, AppendRequestRootTermNext, PTL DEF Spec

THEOREM EntryEdgeConsistencyInvariant == Spec => []EntryEdgeConsistency
BY EntryEdgeConsistencyInit, EntryEdgeConsistencyNext,
    LogVarsTypeOKInvariant, ServerVarsTypeOKInvariant, LeaderVarsTypeOKInvariant,
    MsgTypeOKInvariant, ActiveLeaderFreshHistoricalKeyInvariant,
    AppendRequestRootTermInvariant, PTL
DEF Spec

THEOREM ClusterLogMatchingInvariant == Spec => []LogMatchingInv
    BY LogVarsTypeOKInvariant, EntryEdgeConsistencyInvariant,
        EntryEdgeConsistencyImpliesLogMatching, PTL

THEOREM LogMatchingPrefixEquivalence ==
    LogVarsTypeOK => (LogMatchingInv <=> LogMatchingPrefixInv)
<1> SUFFICES ASSUME LogVarsTypeOK
             PROVE LogMatchingInv <=> LogMatchingPrefixInv
    OBVIOUS
<1>slices. \A i, j \in Server:
                \A n \in (1..Len(log[i])) \cap (1..Len(log[j])):
                    IsPrefix(SubSeq(log[i], 1, n), log[j]) <=>
                    SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
    <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server,
                        NEW n \in (1..Len(log[i])) \cap (1..Len(log[j]))
                 PROVE IsPrefix(SubSeq(log[i], 1, n), log[j]) <=>
                       SubSeq(log[i], 1, n) = SubSeq(log[j], 1, n)
        OBVIOUS
    <2>length. Len(SubSeq(log[i], 1, n)) = n
        BY SequencePrefixTake DEF LogVarsTypeOK
    <2> QED BY <2>length, LenProperties, SMT DEF LogVarsTypeOK, IsPrefix
<1> QED BY <1>slices, LenProperties, SMT
    DEF LogVarsTypeOK, LogMatchingInv, LogMatchingPrefixInv

THEOREM LogMatchingPrefixInvariant == Spec => []LogMatchingPrefixInv
    BY ClusterLogMatchingInvariant, LogVarsTypeOKInvariant, LogMatchingPrefixEquivalence, PTL

=============================================================================
