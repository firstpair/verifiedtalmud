import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveArrival
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:2:4.
MODELING: Mana and Avin on successive entry. Fix the independent suspicious circumstances in Avin’s examples. Omit ambiguous generation identifiers. -/

def mana (together : Prop) (suspicion : Prop) := together ∧ suspicion

def avin (together : Prop) (successive : Prop) (suspicion : Prop) := (together ∨ successive) ∧ suspicion

theorem onlyExtraCases (together : Prop) (successive : Prop) (suspicion : Prop) : avin together successive suspicion ∧ ¬mana together suspicion ↔ successive ∧ ¬together ∧ suspicion := by
  unfold mana avin at *
  grind

theorem implication (together : Prop) (successive : Prop) (suspicion : Prop) : mana together suspicion → avin together successive suspicion := by
  unfold mana avin at *
  grind

end Talmud.SuccessiveArrival
