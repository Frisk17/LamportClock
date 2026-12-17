module

public import Veil

veil module LamportClock

type node
type time
enum kind = {req, ack, rel}

instantiate node_tot : TotalOrder node
instantiate time_tot : TotalOrderWithZero time

open TotalOrder

function clock (n : node) : time
relation critical (n : node) : Bool
relation pending (k : kind) (t : time) (m : node) (n : node) : Bool
relation queue (t : time) (m : node) (n : node) : Bool
function lastRcvd (m : node) (n : node) : time

#gen_state

ghost relation lt (t₀ t₁ : time) := time_tot.le t₀ t₁ ∧ t₀ ≠ t₁

ghost relation le' (t₀ : time) (n₀ : node) (t₁ : time) (n₁ : node) :=
  lt t₀ t₁ ∨ (t₀ = t₁ ∧ le n₀ n₁)

after_init {
  critical N := false
  pending K T M N := false
  clock N := time_tot.zero
  lastRcvd M N := time_tot.zero
  queue T M N := false
}

procedure event (t : time) (n : node) {
  assume lt (clock n) t
  clock n := t
}

procedure sendEvent (k : kind) (t : time) (m : node) (n : node) {
  assume lt (clock m) t
  pending k t m n := true
  clock m := t
}

procedure broadcastEvent (k : kind) (t : time) (n : node) {
  assume lt (clock n) t
  pending k t n N := N ≠ n
  clock n := t
}

procedure recvEvent (t' : time) (k : kind) (t : time) (m : node) (n : node) {
  assume lt (clock n) t'
  assume lt t t'
  assume pending k t m n
  assume ∀ k' t', lt t' t → ¬pending k' t' m n
  clock n := t'
  pending k t m n := false
  lastRcvd m n := t
}

action sendRequest (t : time) (n : node) {
  require ¬critical n
  broadcastEvent req t n
  queue t n n := true
}

action sendRelease (t : time) (n : node) {
  require critical n
  broadcastEvent rel t n
  critical n := false
  queue T n n := false
}

action recvRequest (t' : time) (t : time) (m : node) (n : node) {
  recvEvent t' req t m n
  queue t m n := true
  pending ack t' n m := true
}

action recvAck (t' : time) (t : time) (m : node) (n : node) {
  recvEvent t' ack t m n
}

action recvRelease (t' : time) (t : time) (m : node) (n : node) {
  recvEvent t' rel t m n
  queue T m n := false
}

action enterCritical (t : time) (n : node) {
  require queue t n n
  require ∀ m t', queue t' m n → le' t n t' m
  require ∀ m, m ≠ n → lt t (lastRcvd m n)
  critical n := true
}

safety [mutual_exclusion] critical M ∧ critical N → M = N

temporal [enters_critical] ◇ ⌜∃ n, critical n = true⌝

invariant [lastRcvd_le_clock] time_tot.le (lastRcvd M N) (clock N)
invariant [pendingTime_le_clock] pending K T M N → time_tot.le T (clock M)
invariant [pending_irreflexive] pending K T M N → M ≠ N
invariant [queue_or_pending_of_queue] queue T M M → queue T M N ∨ pending req T M N
invariant [queue_time_lt_lastRcvd]
  M ≠ N → queue T M N → time_tot.le T (lastRcvd M N)
invariant [lt_of_pending_and_queue] pending rel T0 M N → queue T1 M M → lt T0 T1
invariant [lastRcvd_le_sender_clock] time_tot.le (lastRcvd M N) (clock M)
invariant [pending_unique_kind] pending K1 T M N ∧ pending K2 T M N → K1 = K2
invariant [lastRcvd_lt_pending] pending K T M N → lt (lastRcvd M N) T
invariant [critical_witness]
  critical N →
    ∃ t, queue t N N ∧
         (∀ m t', queue t' m N → le' t N t' m) ∧
         (∀ m, m ≠ N → lt t (lastRcvd m N))

#gen_spec

#model_check {node := Fin 2, time := Fin 5} {}

sat trace [initial_state] { }

#check_invariants

