import VerifiedTalmud.Catalog

namespace Talmud.FingerTune
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:7:1–2.
MODELING: Compare Huna’s oral interpretation with Yohanan’s manual signal and oral melody in the answer to the baraita. Treat the vocal melody as given and test the signal separately. -/

def fits (p : Person) (melody : Prop) (hand : Prop) :=
 (p=«rav-huna» ∧ (melody ∧ ¬hand)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (melody ∧ hand))

theorem contrast (melody : Prop) (hand : Prop) : fits «rav-huna» melody hand ∨ fits «rabbi-yochanan-b-napacha» melody hand ↔ melody := by
  have ne : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fits; grind

theorem intersection (melody : Prop) (hand : Prop) : ¬(fits «rav-huna» melody hand ∧ fits «rabbi-yochanan-b-napacha» melody hand) := by
  have ne : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fits; grind

end Talmud.FingerTune
