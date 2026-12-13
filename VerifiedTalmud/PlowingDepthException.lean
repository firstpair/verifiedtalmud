import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 26a:12-13. Rav Pappa objects to exceeding the plowing depth and Rav Huna son of Rav Yehoshua invokes independent excavation.
MODEL: Compare plowing alone with the stated cistern or similar excavation case on one’s own land. Measure depth by whole handbreadths. No general right to cause damage is inferred.
-/
namespace Talmud.PlowingDepthException
open Catalog

def test (v : Person) (x : Prop) (d : Nat) := (v=«rav-pappa» ∧ d≤3) ∨ (v=«rav-huna-b-r-yehoshua» ∧ (d≤3 ∨ x))

theorem criterion (d : Nat) (x : Prop) :
    test «rav-huna-b-r-yehoshua» x d ∧ ¬test «rav-pappa» x d ↔ x ∧ 3<d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (d k : Nat) (x : Prop) (h : test «rav-pappa» x d) :
    test «rav-huna-b-r-yehoshua» x (d+k) ∧ ¬test «rav-pappa» x (d+k) ↔ x ∧ 3-d<k := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.PlowingDepthException
