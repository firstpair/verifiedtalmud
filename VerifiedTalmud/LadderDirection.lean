import VerifiedTalmud.Catalog

namespace Talmud.LadderDirection
open Catalog

/- SOURCE: Makkot 7b:8–10.
MODELING: Test Abbahu’s tentative reading against Yohanan’s classification of a ladder episode by the downward component. Compare labels only without deciding the later alternatives. -/

def downward (p : Person) (ascent localDown : Prop) :=
 (p=«rabbi-abahu» ∧ ¬ascent ∧ localDown) ∨ (p=«rabbi-yochanan-b-napacha» ∧ localDown)

theorem gap (a d : Prop) : downward «rabbi-yochanan-b-napacha» a d ∧ ¬downward «rabbi-abahu» a d ↔ a ∧ d := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-abahu» := by decide
  unfold downward; grind

theorem counter : downward «rabbi-yochanan-b-napacha» True True ∧ ¬downward «rabbi-yochanan-b-napacha» True False := by
  unfold downward at *
  grind

end Talmud.LadderDirection
