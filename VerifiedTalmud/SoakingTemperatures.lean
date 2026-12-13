import VerifiedTalmud.Catalog

namespace Talmud.SoakingTemperatures
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 20:3:1–2.
MODELING: Huna and Yannai as reported by Yohanan. Test the scope of the soaking restriction for cold and lukewarm water. Keep prepared beverages outside the test. -/

def restricted (p : Person) (cold : Prop) (lukewarm : Prop) :=
 (p=«rav-huna» ∧ (lukewarm)) ∨ (p=«rabbi-yannai» ∧ (cold ∨ lukewarm))

theorem contrast (cold : Prop) (lukewarm : Prop) : restricted «rabbi-yannai» cold lukewarm ∧ ¬restricted «rav-huna» cold lukewarm ↔ cold ∧ ¬lukewarm := by
  have ne : «rav-huna» ≠ «rabbi-yannai» := by decide
  unfold restricted; grind

theorem intersection (cold : Prop) (lukewarm : Prop) : lukewarm → restricted «rav-huna» cold lukewarm ∧ restricted «rabbi-yannai» cold lukewarm := by
  have ne : «rav-huna» ≠ «rabbi-yannai» := by decide
  unfold restricted; grind

end Talmud.SoakingTemperatures
