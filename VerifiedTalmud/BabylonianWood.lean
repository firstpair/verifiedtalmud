import VerifiedTalmud.Catalog

namespace Talmud.BabylonianWood
open Catalog

/- SOURCE: Shabbat 20b:3.
MODELING: Two suggested identifications of the Babylonian wood exception. Treat cedar and zaza as independent labels. No identification of zaza with another plant is assumed. -/

def exceptionApplies (p : Person) cedar (zaza : Prop) :=
 (p=«rav-yosef-b-chiyya» ∧ (cedar)) ∨ (p=«rami-b-abba» ∧ (zaza))

theorem contrast cedar (zaza : Prop) : exceptionApplies «rav-yosef-b-chiyya» cedar zaza ∧ ¬exceptionApplies «rami-b-abba» cedar zaza ↔ cedar ∧ ¬zaza := by
  have ne : «rav-yosef-b-chiyya» ≠ «rami-b-abba» := by decide
  unfold exceptionApplies; grind

theorem intersection cedar (zaza : Prop) : ¬exceptionApplies «rav-yosef-b-chiyya» cedar zaza ∧ ¬exceptionApplies «rami-b-abba» cedar zaza ↔ ¬cedar ∧ ¬zaza := by
  have ne : «rav-yosef-b-chiyya» ≠ «rami-b-abba» := by decide
  unfold exceptionApplies; grind

end Talmud.BabylonianWood
