import VerifiedTalmud.Catalog

namespace Talmud.AtonementCondition
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:4:4.
MODELING: Test the broad inclusion against the requirement of indispensability for atonement. -/

def wide (liable : Prop) := liable

def restricted (necessary : Prop) (liable : Prop) := liable → necessary

theorem disputedService (necessary : Prop) (liable : Prop) : ¬necessary → (wide liable ↔ ¬restricted necessary liable) := by
  unfold wide restricted at *
  grind

theorem distinguishingNecessityFromSufficiency (necessary : Prop) : necessary → restricted necessary False ∧ restricted necessary True ∧ ¬wide False := by
  unfold wide restricted at *
  grind

end Talmud.AtonementCondition
