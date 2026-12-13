import VerifiedTalmud.Catalog

namespace Talmud.DessertBlessing
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:5:5.
MODELING: Model the answer to the objection about Marinos as a comparison of schools on the blessing for a prior dish and on bread. Use the local explanation equating his example with the prior-dish case. No general taxonomy of foods is assumed. -/

def caseFits (speaker : Person) (shammai breadFirst : Prop) :=
  speaker = «marinos-b-rebbi-joshua» ∧ ¬ (breadFirst ∧ ¬ shammai)

theorem possible (school : Prop) :
    caseFits «marinos-b-rebbi-joshua» school False ∧
    caseFits «marinos-b-rebbi-joshua» (¬ school) False := by
  simp [caseFits]

theorem diagnostic (b : Prop) :
    (caseFits «marinos-b-rebbi-joshua» True b ∧
      ¬ caseFits «marinos-b-rebbi-joshua» False b) ↔ b := by
  simp [caseFits]

theorem samples (first : Nat → Prop) :
    (∀ i, caseFits «marinos-b-rebbi-joshua» False (first i)) ↔ ¬ ∃ i, first i := by
  simp [caseFits]

end Talmud.DessertBlessing
