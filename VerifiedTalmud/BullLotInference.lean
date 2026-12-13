import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:1:10. Zeira invokes mutual dependence to infer liability before the lot from the absence of an expected exception.
MODEL: Make completeness of the teaching and applicability to this stage explicit. The subsequent distinction between stages tests the latter premise.
-/
namespace Talmud.BullLotInference
open Catalog

def test (v : Person) (e c s x : Prop) := v=«rav-zera» ∧ ((e ∧ c ∧ s → x))

theorem criterion (e c s : Prop) (q : test «rav-zera» e c s False) (h : c) :
    (e → ¬s) ∧ (s → ¬e) := by
  simp [test] at * <;> grind

theorem boundary (c s : Prop) :
    (test «rav-zera» True c s False ∧ test «rav-zera» False c s False) ↔ ¬c ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.BullLotInference
