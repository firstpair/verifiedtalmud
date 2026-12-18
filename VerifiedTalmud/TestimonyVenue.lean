import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TestimonyVenue
open Catalog

/- SOURCE: Shevuot 31a:16–19.
MODELING: Assume the other conditions of liability for denial of testimony. Model the explanation offered before Rav Pappa, without making him the author. -/

def imported (p : Person) (self court : Prop) :=
  p = «rabbi-meir» ∧ (self ∨ court)

def attribution17 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "פפא", "בדון", "מינה", "ומינה", "בדון", "מינה", "ואוקי", "באתרה", "קא", "מיפלגי"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution17.drop 3).take 2 = ["דרב", "פפא"]) else
  false

theorem disagreement (self court : Prop) :
    (participant «rav-pappa» = true) ∧
    ((imported «rabbi-meir» self court ∧ ¬ court) ↔ self ∧ ¬ court) := by
  refine ⟨by decide, ?_⟩
  simp [imported]
  <;> grind

theorem venueImmaterial (self : Prop) :
    (participant «rav-pappa» = true) ∧
    ((∀ c : Prop, imported «rabbi-meir» self c) ↔ self) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    exact (h False).2.resolve_right id
  · exact fun h _ => ⟨rfl,Or.inl h⟩

end Talmud.TestimonyVenue
