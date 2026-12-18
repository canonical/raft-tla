<!-- raft_proof.md © 2026 by Canonical Ltd. is licensed under CC BY-NC-SA 4.0. -->

The spec does not use history variables. Election and replication histories are
reconstructed from the set of all messages ever sent. An only-growing set is
used to model the network as it models reorderings, losing messages (never
receiving them), and duplication (receiving multiple times).

The explanation below will focus on the high-level details for proving all the
safety invariants defined in the Raft paper[^1]. The actual proofs are
lengthier as they need to formalize all assumptions and rebuild the needed
history for messages.

All of the proofs are done by induction, i.e. there is a big inductive
invariant from which safety is derived. However, there are many auxiliary
results and theorems that make reasoning about the state simpler by dealing
with high-level concepts like log prefixes instead of log entries.

# Election safety
> at most one leader can be elected in a given term

It is proved by inductively proving that:
* To become leader in a given term, a candidate needs a quorum of votes
  (messages) that grant the vote.
* A server cannot grant a vote to two different servers in the same term
  because `votedFor` is set after the first vote and only cleared after
  updating the term.
* There cannot be two quorums of granted votes that elect two leaders as the
  quorums necessarily intersect. Pick a member in the intersection; by the
  previous property it will have voted for one server or the other.

# Leader append-only
> a leader never overwrites or deletes entries in its log; it only appends new entries

It can be established inductively by noting that if a server `l` is a leader, no
action apart from ClientRequest changes the log. The only other possible action
is handling an AppendEntries; however, by Election Safety there cannot be
another leader in the same term:
* The sender is a leader on a higher term, `l` becomes a follower,
* The sender is on a lower term, `l` rejects the message.
* The sender is on the same term, impossible because of Election Safety.

# Log matching
> if two logs contain an entry with the same index and term, then the logs are identical in all entries up through the given index

It is proved inductively by combining several facts:
* Election safety implies for a given term there is only one leader that can
  create entries. Because of Leader append-only, the log only grows, so any
  `(term, index)` pair is unique.
* We establish that all actions that change the log preserve the prefix:
    * If a leader appends, it is the first time that entry is "seen" by the
      cluster. It creates a new prefix at `(term, index)`.
    * When a follower appends `e` to their log, it first truncates the log so
      that the entry prior to the append matches the entry prior to `e` in the
      leader _at the time the message was sent_. Because they match, it is the
      same prefix.

Going action by action we establish inductively that each entry identifies a
prefix.

The real proof is a bit more complex as it has to recreate the whole history to
know that the prefix is unique. This is done by stitching together past
AppendEntries messages. Note that not all prefixes can be restored: if no
AppendEntries was sent for an entry and it was later overwritten, then that
entry is lost. It does not matter, since for the induction we are interested in
the prefixes in the current state and in making sure Next preserves the
property.

# Leader completeness and State machine safety
> if a log entry is committed in a given term, then that entry will be present in the logs of the leaders for all higher-numbered terms.

> if a server has applied a log entry at a given index to its state machine, no other server will ever apply a different log entry for the same index

These two properties are by far the two most difficult to prove, especially in
an asynchronous context where servers communicate via message passing.

The first high-level idea is the following: there are two types of committed
entries, those committed in the same term they were appended and the rest. The
latter are committed by Log matching once an entry in the current term is
committed. For this proof, we will focus only on the former.

The trick is to realize that the entries are "stable in the cluster" (cluster
agreed from now on) **before** they are committed by the Leader. If an entry
appended in this term is replicated to a majority of servers then it is going
to be found in the next leader; it does not need to be committed in the Raft
sense. Crucially, the proof establishes that this set is ever-growing by
induction.

More than that, it turns out the leader necessarily has a bigger set of entries
than the cluster agreed set; this is the key realization. The leader will
contain all candidate entries "that could be cluster agreed" at the point in
time it becomes leader. Let's see it with an example:
```
1. We have five servers: A, B, C, D and E. A is the leader, all are at term 3
   and have the same log.
2. A appends an entry `e` and sends AppendEntries to all. At this point `e` can
   be cluster agreed as all servers are on the same term.
3. E times out and becomes a Candidate and sends RequestVotes to all at term 4.
4. E does not have `e`, so it can only be elected if `e` ceases to be a
   candidate entry first. Which case applies depends on message ordering:
    4.1. B and C receive AppendEntries first and append `e`. Then `e` is
         cluster agreed, and in particular it remains a candidate entry. Eventually,
         E fails the election because of log freshness check.
    4.2. B and C receive RequestVotes first, bumping their term without
         appending `e`. They will reject any delayed AppendEntries from term 3,
         so `e` can be held by at most A and D, fewer than a majority. `e` is
         no longer a candidate. As a consequence, E could now be elected
         leader.
```

By using this property the proof can model two sets "cluster agreed" and
"candidate to cluster agreed" and how they change after `Next`. It can then
be proved that new leaders contain all candidates (as we saw before), which
implies they have all cluster agreed entries.

In the real proof we establish **stronger** results which limit the possible
behaviors further (e.g. servers cannot swap their logs even if it does not
violate the invariants above).

Lastly, we connect the notion of "cluster agreed" to being committed by using
Log matching and "commit certificates", which establish that committing a
later entry commits the whole prefix.

# Bonus: a note on blocking
Quorums in Raft are usually defined as a majority of the servers. This is
unnecessary, as the only requirement is that every two quorums intersect. In
the proof we capture this notion in what we call "Blocking", which is an
important part of the reasoning.

A simple example illustrates the flexibility of the notion of "cluster agreed":
```
1. 4 node cluster (A, B, C and D). All at term 3 with the same log, A is the
   leader.
2. A appends an entry and replicates it to B.
3. At this point, any election requires a majority; let's assume D campaigns. D
   needs 3 votes, so any majority will intersect with {A, B}, which have the
   entry and will not vote for D.
4. Despite the entry not being replicated to a majority, every election quorum
   intersects {A, B}, and D can never be leader.
```

As a side-note, when proving membership changes (not in this proof), Blocking is
crucial.

[^1]: Figure 3, https://raft.github.io/raft.pdf.
