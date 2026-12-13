import VerifiedTalmud.Catalog

namespace Talmud.HostilityRationale
open Catalog

/- SOURCE: Avodah Zarah 26a:12–14.
MODELING: Compare Joseph’s proposed paid-service extension with Abaye’s counterargument that a credible excuse removes hostility. Model this rationale alone. -/

def hostilityRationale (p : Person) (paid : Prop) (refusal : Prop) (excuse : Prop) :=
 (p=«rav-yosef-b-chiyya» ∧ (paid ∧ refusal)) ∨ (p=abaye ∧ (paid ∧ refusal ∧ ¬excuse))

theorem contrast (paid : Prop) (refusal : Prop) (excuse : Prop) : hostilityRationale «rav-yosef-b-chiyya» paid refusal excuse ∧ ¬hostilityRationale abaye paid refusal excuse ↔ paid ∧ refusal ∧ excuse := by
  have ne : «rav-yosef-b-chiyya» ≠ abaye := by decide
  unfold hostilityRationale; grind

theorem intersection (paid : Prop) (refusal : Prop) (excuse : Prop) : ¬hostilityRationale «rav-yosef-b-chiyya» paid refusal excuse ∧ ¬hostilityRationale abaye paid refusal excuse ↔ ¬paid ∨ ¬refusal := by
  have ne : «rav-yosef-b-chiyya» ≠ abaye := by decide
  unfold hostilityRationale; grind

end Talmud.HostilityRationale
