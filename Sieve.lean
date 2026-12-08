import Std

namespace SkolemAudit

def dot : List Int → List Int → Int
  | a :: as, b :: bs => a*b + dot as bs
  | _, _ => 0

def step (a w : List Int) := w.tail ++ [dot a w]

def reduce (q : Int) (w : List Int) := w.map (· % q)

theorem dot_reduce (q : Int) (a w : List Int) :
    dot a (reduce q w) % q = dot a w % q := by
  induction a generalizing w with
  | nil => simp [dot]
  | cons c cs ih =>
    cases w with
    | nil => simp [reduce, dot]
    | cons b bs =>
      simp only [reduce, List.map_cons, dot]
      rw [Int.add_emod, Int.add_emod (c*b), ← ih bs]
      simp [reduce, Int.mul_emod]

def modStep (q : Int) (a w : List Int) := w.tail ++ [dot a w % q]

theorem commute (q : Int) (a w : List Int) :
    modStep q a (reduce q w) = reduce q (step a w) := by
  simp only [modStep, step, reduce, List.map_append, List.map_cons, List.map_nil]
  rw [show dot a (List.map (fun x => x % q) w) % q = dot a w % q from dot_reduce q a w]
  cases w <;> rfl

def orbit {α} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => f (orbit f x n)

theorem orbit_reduce (q : Int) (a w : List Int) (n : Nat) :
    orbit (modStep q a) (reduce q w) n = reduce q (orbit (step a) w n) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [orbit, ih] using commute q a (orbit (step a) w n)

theorem zero_survives (q : Int) (a w : List Int) (n : Nat)
    (h : (orbit (step a) w n).headD 0 = 0) :
    (orbit (modStep q a) (reduce q w) n).headD 0 = 0 := by
  rw [orbit_reduce]
  cases he : orbit (step a) w n with
  | nil => rfl
  | cons b bs =>
    simp [he] at h
    simp [reduce, h]

theorem bounded_iff {u : Nat → Int} {B : Nat}
    (bound : (∃ n, u n = 0) → ∃ n ≤ B, u n = 0) :
    (∃ n, u n = 0) ↔ ∃ n ≤ B, u n = 0 :=
  ⟨bound, fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩

end SkolemAudit
