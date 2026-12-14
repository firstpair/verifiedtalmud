import VerifiedTalmud.Catalog

namespace Talmud.TwoProhibitionTexts
open Catalog

/- SOURCE: Keritot 4b:5–8.
MODELING: Treat first and second as coverage by the perpetual statute and ox terms. Compare the Sages' split reading with Yehuda's placement of the second term also in the sacred context. -/

def split (sacred : Prop) (first : Prop) (second : Prop) := (first ↔ sacred) ∧ (second ↔ ¬sacred)

def joint (p : Person) (sacred : Prop) (first : Prop) (second : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (first ↔ sacred) ∧ (second ↔ sacred)

theorem distributionOfCoverage (sacred : Prop) (first : Prop) (second : Prop) : split sacred first second → (first ∨ second) ∧ ¬(first ∧ second) := by
  unfold split at *
  grind

theorem discriminatingDuplication (sacred : Prop) (first : Prop) (second : Prop) : joint «rabbi-yehudah-b-ilai» sacred first second → ((first ∧ second) ↔ sacred) ∧ ¬split sacred first second := by
  unfold split joint at *
  grind

end Talmud.TwoProhibitionTexts
