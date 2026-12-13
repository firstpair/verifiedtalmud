import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 11a:13-14. Rav Yehuda locates disagreement about the mezuzah in structures also used for adornment, inviting the objection about ordinary storehouses.
MODEL: Test whether a positive obligation follows from this reading for the listed buildings. Flags a and d mean adornment and the obligating opinion, while f marks the separate filthy facilities.
-/
namespace Talmud.BarnUseDisagreement
open Catalog

def test (v : Person) (a d f : Prop) := v=«rav-yehudah-b-yechezkel» ∧ (a ∧ d ∧ ¬f)

theorem criterion (a f : Prop) :
    test «rav-yehudah-b-yechezkel» a True f ∧ ¬test «rav-yehudah-b-yechezkel» a False f ↔ a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (d f : Prop) :
    ¬test «rav-yehudah-b-yechezkel» False d f ∧ (test «rav-yehudah-b-yechezkel» True d f ↔ d ∧ ¬f) := by
  simp [test] at * <;> grind

end Talmud.BarnUseDisagreement
