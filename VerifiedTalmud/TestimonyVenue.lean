import VerifiedTalmud.Catalog

namespace Talmud.TestimonyVenue
open Catalog

/- SOURCE: Shevuot 31a:16–19.
MODELING: Assume the other conditions of liability for denial of testimony. Model the explanation offered before Rav Pappa, without making him the author. -/

def imported (p : Person) (self court : Prop) :=
  p = «rabbi-meir» ∧ (self ∨ court)

theorem disagreement (self court : Prop) :
    (imported «rabbi-meir» self court ∧ ¬ court) ↔ self ∧ ¬ court := by
  simp [imported]
  <;> grind

theorem venueImmaterial (self : Prop) :
    (∀ c : Prop, imported «rabbi-meir» self c) ↔ self := by
  constructor
  · intro h
    exact (h False).2.resolve_right id
  · exact fun h _ => ⟨rfl,Or.inl h⟩

end Talmud.TestimonyVenue
