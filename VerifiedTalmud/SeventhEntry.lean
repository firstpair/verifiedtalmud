import VerifiedTalmud.Catalog

namespace Talmud.SeventhEntry
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 3:5:5.
MODELING: Compare the stated triggers only. Rav specifies seventh-day reentry. Samuel specifies reentry that day after both sprinklings and immersion. Eliezer rejects the same-day conclusion in both examples. An omitted condition is left unasserted. -/

def trigger (p : Person) (seventh prepared : Prop) :=
  (p = rav ∧ seventh) ∨ (p = «shmuel-(amora)» ∧ prepared)

theorem common (s t : Prop) :
    (trigger rav s t ∧ trigger «shmuel-(amora)» s t) ↔ s ∧ t := by
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold trigger
  grind

theorem separation (s t : Prop) :
    ((trigger rav s t ∨ trigger «shmuel-(amora)» s t) ∧ ¬trigger Person.eliezer s t) ↔
    s ∨ t := by
  have a : Person.eliezer ≠ rav := by decide
  have b : Person.eliezer ≠ «shmuel-(amora)» := by decide
  unfold trigger
  grind

end Talmud.SeventhEntry
