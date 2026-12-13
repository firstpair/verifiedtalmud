import VerifiedTalmud.Catalog

namespace Talmud.RegionalCoin
open Catalog

/- SOURCE: Bava Kamma 97b:1–4.
MODELING: Shmuel’s Meishan option as restricted by Rav Nahman. Assume the coin circulates there and transfer remains possible. Distinguish unrestricted exchange from the situation of friction between kingdoms. -/

def tender (voice gloss : Person) (friction travel : Prop) := voice=«shmuel-(amora)» ∧ gloss=«rav-nachman-b-yaakov» ∧ (¬friction ∨ travel)

theorem trip (f : Prop) : tender «shmuel-(amora)» «rav-nachman-b-yaakov» f True ∧ ¬tender «shmuel-(amora)» «rav-nachman-b-yaakov» f False ↔ f := by
  unfold tender at *
  grind

theorem failure (f t : Prop) : ¬tender «shmuel-(amora)» «rav-nachman-b-yaakov» f t ↔ f ∧ ¬t := by
  unfold tender at *
  grind

end Talmud.RegionalCoin
