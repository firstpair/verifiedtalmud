import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 78b:4. Rava preserves agreement on shoe status while locating the dispute in a precaution about slipping off and carrying.
MODEL: Test the risk argument only. The carrying distance is measured in cubits and the two positions are left unnamed.
-/
namespace Talmud.FootwearPrecaution
open Catalog

def test (v : Person) (slips : Prop) (distance : Nat) (decree : Prop) := v=«rava» ∧ decree ∧ slips ∧ 4≤distance

theorem criterion (s : Prop) (d : Nat) :
    test «rava» s d True ∧ ¬test «rava» s d False ↔ s ∧ 4≤d := by
  simp [test] at * <;> grind

theorem boundary (d k : Nat) (_h : d<4) :
    test «rava» True (d+k) True ↔ 4-d≤k := by
  simp [test] at * <;> grind

end Talmud.FootwearPrecaution
