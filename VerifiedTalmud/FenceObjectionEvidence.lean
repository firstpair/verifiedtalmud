import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 29b:18-21. The wall-contact explanation blocks an inference from the fence before the unattributed pit ruling supplies an independent argument.
MODEL: Test liability for abandoned hazards using either the ordinary-contact rebuttal or the independent pit comparison, treated as conditionally accepted.
-/
namespace Talmud.FenceObjectionEvidence
open Catalog

def test (v w : Person) (a p l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rav-aha-b-rav-iqa» ∧ ((¬a → l) ∧ (p → l))

theorem criterion (a p : Prop) :
    test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» a p True ∧ test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» a p False ↔ a ∧ ¬p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-aha-b-rav-iqa»] at * <;> grind

theorem boundary (a p l : Prop) (h : test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» a p l) (q : ¬l) :
    a ∧ ¬p ∧ ¬test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» a True l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-aha-b-rav-iqa»] at * <;> grind

end Talmud.FenceObjectionEvidence
