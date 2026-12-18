import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HiddenConduct
open Catalog
set_option autoImplicit false

/- Reconstruct two different scopes. neither predicate asserts permission. -/
def scope (speaker : Person) (overwhelmed canResist secret : Prop) :=
  (speaker = «rabbi-ilai-(i)» ∧ overwhelmed ∧ ¬canResist) ∨
  (speaker = «rav-yosef-b-chiyya» ∧ secret ∧ canResist)

def attribution18 : List String := ["איני", "והתניא", "כל", "שלא", "חס", "על", "כבוד", "קונו", "ראוי", "לו", "שלא", "בא", "לעולם", "מה", "היא", "רבה", "אומר", "זה", "המסתכל", "בקשת", "רב", "יוסף", "אומר", "זה", "העובר", "עבירה", "בסתר"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((attribution18.drop 15).take 1 = ["רבה"]) else
  false

theorem disjoint (o c s : Prop) :
    (participant «rabbah-b-nachmani» = true) ∧
    (¬(scope «rabbi-ilai-(i)» o c s ∧ scope «rav-yosef-b-chiyya» o c s)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-ilai-(i)» ≠ «rav-yosef-b-chiyya» := by decide
  unfold scope
  grind

theorem coverage (c : Prop) :
    (participant «rabbah-b-nachmani» = true) ∧
    (scope «rabbi-ilai-(i)» True c True ∨ scope «rav-yosef-b-chiyya» True c True) := by
  refine ⟨by decide, ?_⟩
  by_cases h : c
  · exact .inr (.inr ⟨rfl,trivial,h⟩)
  · exact .inl (.inl ⟨rfl,trivial,h⟩)

theorem invisible_difference :
    (participant «rabbah-b-nachmani» = true) ∧
    (¬∃ f : Prop → Prop → Prop, ∀ o c s, f o s ↔ scope «rabbi-ilai-(i)» o c s) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have hn : «rabbi-ilai-(i)» ≠ «rav-yosef-b-chiyya» := by decide
  have a := h True True True
  have b := h True False True
  simp [scope,hn] at a b
  contradiction

end Talmud.HiddenConduct
