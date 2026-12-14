import VerifiedTalmud.Catalog

namespace Talmud.CharityAnalogy
open Catalog

/- SOURCE: Ketubot 68a:2.
MODELING: Read Yehoshua ben Korha’s comparison as a sufficient condition for figurative classification. Keep literal worship distinct. -/

def lesson (p : Person) (avoidance : Prop) (comparison : Prop) := p=«rabbi-yehoshua-b-korha» ∧ (avoidance → comparison)

def literalReading (comparison : Prop) (literal : Prop) := comparison → literal

theorem excessInference (avoidance : Prop) (comparison : Prop) (literal : Prop) : lesson «rabbi-yehoshua-b-korha» avoidance comparison → avoidance → ¬literal → comparison ∧ ¬literalReading comparison literal := by
  unfold lesson literalReading at *
  grind

theorem evidenceLimit (avoidance : Prop) (comparison : Prop) (literal : Prop) : lesson «rabbi-yehoshua-b-korha» avoidance comparison → literalReading comparison literal → ¬literal → ¬comparison ∧ ¬avoidance := by
  unfold lesson literalReading at *
  grind

end Talmud.CharityAnalogy
