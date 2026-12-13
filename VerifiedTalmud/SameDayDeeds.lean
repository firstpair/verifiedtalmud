import VerifiedTalmud.Catalog

namespace Talmud.SameDayDeeds
open Catalog

/- SOURCE: Ketubot 94b:7–10.
MODELING: The deeds to Rami bar Hama and Mar Ukva bar Hama are on the same date. Treat the original hour criterion separately from Nahman’s two objections to a later appeal to judicial discretion. -/

def firstDeed (p : Person) (morning evening : Nat) :=
 (p=«rami-b-hama» ∧ morning<evening) ∨ (p=«mar-ukva-b-chama» ∧ evening<morning)
def objection (p : Person) (judge original : Prop) :=
 p=«rav-nachman-b-yaakov» ∧ (¬judge ∨ ¬original)

theorem priority (a b : Nat) (h : a≠b) : firstDeed «rami-b-hama» a b ↔ ¬firstDeed «mar-ukva-b-chama» a b := by
  have ne : «rami-b-hama» ≠ «mar-ukva-b-chama» := by decide
  unfold firstDeed; grind

theorem retrospective (d : Prop) : objection «rav-nachman-b-yaakov» False d ∧ ¬objection «rav-nachman-b-yaakov» True d ↔ d := by
  unfold objection; grind

end Talmud.SameDayDeeds
