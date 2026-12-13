import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 36a:7-10. The Gemara emends the produce example under Yose from becoming fit to becoming mixed.
MODEL: Hold the moment of change uncertain and assume the change reverses fitness. Track the presumption from a known initial state.
-/
namespace Talmud.EruvPriorFitness
open Catalog

def valid (v : Person) (known initiallyFit : Prop) :=
  v=«rabbi-yose-b-chalafta» ∧ known ∧ initiallyFit

theorem correction (k f : Prop) :
    ¬(valid «rabbi-yose-b-chalafta» k f ↔ valid «rabbi-yose-b-chalafta» k (¬f)) ↔ k := by
  simp [valid] <;> grind

theorem ambiguous :
    ¬∃ rule : Prop → Prop, ∀ k f, valid «rabbi-yose-b-chalafta» k f ↔ rule k := by
  rintro ⟨r,h⟩; have a:=h True True; have b:=h True False; simp [valid] at a b; grind

end Talmud.EruvPriorFitness
