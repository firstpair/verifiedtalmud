import VerifiedTalmud.Catalog

namespace Talmud.BreachPresumption
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:9:4.
MODELING: In Hama bar Ashi’s account one escape defeats a universal factual presumption. Legal relief through a breach is a separate rule. No conclusion on hiding places. -/

def evidence (p : Person) (escaped : Prop) (universal : Prop) := p=«rav-hama-b-ashi» ∧ escaped ∧ (universal → ¬escaped)

def rule (breach : Prop) (relief : Prop) := breach → relief

theorem defeatedPresumption (escaped : Prop) (universal : Prop) : evidence «rav-hama-b-ashi» escaped universal → ¬universal := by
  unfold evidence at *
  grind

theorem distinctGrounds  : evidence «rav-hama-b-ashi» True False ∧ rule False False ∧ rule True True := by
  unfold evidence rule at *
  grind

end Talmud.BreachPresumption
