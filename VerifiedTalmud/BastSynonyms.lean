import VerifiedTalmud.Catalog

namespace Talmud.BastSynonyms
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 2:1:2.
MODELING: Model the reconciliation extensionally, as two descriptions picking out the same material. Other bars are held fixed. -/

def firstTest (p : Person) (first : Prop) (other : Prop) := p=«rabbi-chiyya-b-abba» ∧ (first ∨ other)

def secondTest (second : Prop) (other : Prop) := second ∨ other

theorem disagreementTest (first : Prop) (second : Prop) (other : Prop) : ¬(firstTest «rabbi-chiyya-b-abba» first other ↔ secondTest second other) ↔ ¬(first ↔ second) ∧ ¬other := by
  unfold firstTest secondTest at *
  grind

theorem whatAgreementProves (first : Prop) (second : Prop) : (∀ b : Prop, firstTest «rabbi-chiyya-b-abba» first b ↔ secondTest second b) ↔ (first ↔ second) := by
  unfold firstTest secondTest
  constructor
  · intro h
    specialize h False
    grind
  · grind

end Talmud.BastSynonyms
