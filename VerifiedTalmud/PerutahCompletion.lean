import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:3:6. The discussion contrasts a sub-perutah benefit capable of completion with another case that cannot be supplemented.
MODEL: Model only the arithmetic premise of the response, with a positive benefit and a fixed unit in subdivisions. This does not decide reimbursement or the offering.
-/
namespace Talmud.PerutahCompletion
open Catalog

def test (c : Prop) (b p k : Nat) := 0<b ∧ b<p ∧ c ∧ p≤b+k

theorem criterion (c : Prop) (b p k : Nat) (h : 0<b) (q : b<p) :
    test c b p k ↔ c ∧ p-b≤k := by
  simp [test] at * <;> grind

theorem boundary (b p k : Nat) (h : test True b p k) :
    0<k ∧ test True b p (p-b) ∧ ¬test False b p k := by
  simp [test] at * <;> grind

end Talmud.PerutahCompletion
