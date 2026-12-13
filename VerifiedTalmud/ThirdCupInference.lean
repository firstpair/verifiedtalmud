import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117b:20. Rav Ḥanan infers a general requirement from the third cup. Rava explains its use by allocating duties to cups already instituted.
MODEL: Compare two explanations for using a cup at Grace. Rava’s alternative is a countermodel to necessity, leaving his general law open.
-/
namespace Talmud.ThirdCupInference
open Catalog

def test (v : Person) (festival allocation : Prop) := v=«rav-hanan» ∨ v=«rava» ∧ festival ∧ allocation

theorem criterion (f a : Prop) :
    test «rav-hanan» f a ∧ test «rava» f a ↔ f ∧ a := by
  simp [test,«rav-hanan»,«rava»] at * <;> grind

theorem boundary (f : Prop) :
    (∀ a : Prop, test «rav-hanan» f a ∧ ¬test «rava» f a) ↔ ¬f := by
  constructor
  · intro h
    simpa [test,«rav-hanan»,«rava»] using h True
  · intro h a
    simp [test,«rav-hanan»,«rava»,h]

end Talmud.ThirdCupInference
