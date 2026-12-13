import VerifiedTalmud.Catalog

namespace Talmud.NewBowl
open Catalog
set_option autoImplicit false

/-! Source quality, vessel condition and capacity are independent
questions. A quantity is specified in quarter-log units. -/
inductive Dose where | first | reduced
def source : Dose → Option Person
  | .first => none
  | .reduced => some «rabbi-yehudah-b-ilai»
def volume : Dose → Nat
  | .first => 2
  | .reduced => 1

theorem one_fits (d : Dose) (n : Nat) (h : 0 < n) (k : n < 2) :
    volume d ≤ n ↔ source d = some «rabbi-yehudah-b-ilai» := by
  cases d <;> simp [volume,source] <;> omega

theorem batches (n stock : Nat) :
    volume .first * n ≤ stock ↔ volume .reduced * (2*n) ≤ stock := by
  simp [volume]

def accepts (p : Option Person) (spring : Prop) :=
  p = none ∨ (p = some «rabbi-yishmael-b-elisha» ∧ spring)

theorem water (s : Prop) :
    (accepts none s ↔ accepts (some «rabbi-yishmael-b-elisha») s) ↔ s := by
  simp [accepts]

/-- The final explanation leaves a precisely even split open. -/
def fragment (lost kept : Nat) : Option Bool :=
  if lost < kept then some true else if kept < lost then some false else none

theorem gap (x y : Nat) : fragment x y = none ↔ x = y := by
  unfold fragment
  split
  · simp_all <;> omega
  · split <;> simp_all <;> omega

theorem monotone (a b c d : Nat) (h : fragment a b = some true)
    (lost : c ≤ a) (kept : b ≤ d) : fragment c d = some true := by
  have k : a < b := by
    unfold fragment at h
    split at h
    · assumption
    · split at h <;> contradiction
  unfold fragment
  simp [show c < d by omega]

end Talmud.NewBowl
