import VerifiedTalmud.Catalog

namespace Talmud.HallAndName
open Catalog

/- SOURCE: Bava Batra 7a:11–13.
MODELING: Contrast Shimi bar Ashi's nominal defense with the rejoinder that division may preserve ancestral use. Suppose the prior use requires light. Do not impose that condition on ordinary sales by name. -/

def nominal (p : Person) (calledHall : Prop) := p=«rav-shimi-b-ashi» ∧ calledHall

def ancestral (calledHall : Prop) (lit : Prop) (partition : Prop) := calledHall ∧ (partition → lit)

theorem exceptionForDivision (calledHall : Prop) (lit : Prop) (partition : Prop) : nominal «rav-shimi-b-ashi» calledHall ∧ ¬ancestral calledHall lit partition ↔ calledHall ∧ partition ∧ ¬lit := by
  unfold nominal ancestral at *
  grind

theorem effectOfContext (calledHall : Prop) (lit : Prop) : ¬(ancestral calledHall lit True ↔ ancestral calledHall lit False) ↔ nominal «rav-shimi-b-ashi» calledHall ∧ ¬lit := by
  unfold nominal ancestral at *
  grind

end Talmud.HallAndName
