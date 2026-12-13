import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 3:5:7. Rabbi Abbahu explains a four-cubit separation rule keyed to ability to eat an olive measure of grain.
MODEL: Model clearance of the stated distance condition alone with integral cubits, not a general permission.
-/
namespace Talmud.GrainCapacityDistance
open Catalog

def test (v : Person) (c : Prop) (d : Nat) := v=«rabbi-abahu» ∧ ((c → 4≤d))

theorem criterion (d : Nat) :
    test «rabbi-abahu» False d ∧ ¬test «rabbi-abahu» True d ↔ d<4 := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (d k : Nat) (q : ¬test «rabbi-abahu» c d) :
    test «rabbi-abahu» c (d+k) ↔ 4-d≤k := by
  simp [test] at * <;> grind

end Talmud.GrainCapacityDistance
