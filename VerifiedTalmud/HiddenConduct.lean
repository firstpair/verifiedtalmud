import VerifiedTalmud.Catalog

namespace Talmud.HiddenConduct
open Catalog
set_option autoImplicit false

/- Reconstruct two different scopes. neither predicate asserts permission. -/
def scope (speaker : Person) (overwhelmed canResist secret : Prop) :=
  (speaker = «rabbi-ilai-(i)» ∧ overwhelmed ∧ ¬canResist) ∨
  (speaker = «rav-yosef-b-chiyya» ∧ secret ∧ canResist)

theorem disjoint (o c s : Prop) :
    ¬(scope «rabbi-ilai-(i)» o c s ∧ scope «rav-yosef-b-chiyya» o c s) := by
  have h : «rabbi-ilai-(i)» ≠ «rav-yosef-b-chiyya» := by decide
  unfold scope
  grind

theorem coverage (c : Prop) :
    scope «rabbi-ilai-(i)» True c True ∨ scope «rav-yosef-b-chiyya» True c True := by
  by_cases h : c
  · exact .inr (.inr ⟨rfl,trivial,h⟩)
  · exact .inl (.inl ⟨rfl,trivial,h⟩)

theorem invisible_difference :
    ¬∃ f : Prop → Prop → Prop, ∀ o c s, f o s ↔ scope «rabbi-ilai-(i)» o c s := by
  rintro ⟨f,h⟩
  have hn : «rabbi-ilai-(i)» ≠ «rav-yosef-b-chiyya» := by decide
  have a := h True True True
  have b := h True False True
  simp [scope,hn] at a b
  contradiction

end Talmud.HiddenConduct
