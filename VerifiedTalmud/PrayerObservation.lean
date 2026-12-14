import VerifiedTalmud.Catalog

namespace Talmud.PrayerObservation
open Catalog

/- SOURCE: Berakhot 30b:3.
MODELING: Represent Yohanan’s observation of Yannai’s second prayer by the two suggested explanations. A corrective repetition presupposes initial inattention. Do not infer that the witness verified concentration. -/

def evidence (witness subject : Person) (a r f : Prop) := witness=«rabbi-yochanan-b-napacha» ∧ subject=«rabbi-yannai» ∧ (a ∨ r) ∧ (r → ¬f)

theorem exclusion (additional : Prop) (repair : Prop) (firstFocused : Prop) : evidence «rabbi-yochanan-b-napacha» «rabbi-yannai» additional repair firstFocused → firstFocused → additional ∧ ¬repair := by
  unfold evidence at *
  grind

theorem competingReconstructions  : evidence «rabbi-yochanan-b-napacha» «rabbi-yannai» False True False ∧ evidence «rabbi-yochanan-b-napacha» «rabbi-yannai» True False True := by
  unfold evidence at *
  grind

end Talmud.PrayerObservation
