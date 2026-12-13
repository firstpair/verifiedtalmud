import VerifiedTalmud.Catalog

namespace Talmud.TwoTitheSources
open Catalog

/- SOURCE: Menachot 31a:4–8.
MODELING: Compare the two alternative instructions attributed to Rabbi Tarfon. Hold the mixture exempt at Torah level and model the proposed replacements as substitutions of exempt for exempt. The alternative premises concern markets and ownership. -/

def first (p : Person) (marketExempt : Prop) (otherExempt : Prop) (mixtureExempt : Prop) := p=«rabbi-tarfon» ∧ mixtureExempt ∧ marketExempt ∧ ¬otherExempt

def second (p : Person) (marketExempt : Prop) (otherExempt : Prop) (mixtureExempt : Prop) := p=«rabbi-tarfon» ∧ mixtureExempt ∧ ¬marketExempt ∧ otherExempt

theorem whichReportFits (marketExempt : Prop) (otherExempt : Prop) (mixtureExempt : Prop) : first «rabbi-tarfon» marketExempt otherExempt mixtureExempt ∨ second «rabbi-tarfon» marketExempt otherExempt mixtureExempt ↔ mixtureExempt ∧ ¬(marketExempt ↔ otherExempt) := by
  unfold first second at *
  grind

theorem effectOfChangingBothPremises (marketExempt : Prop) (otherExempt : Prop) (mixtureExempt : Prop) : first «rabbi-tarfon» marketExempt otherExempt mixtureExempt → second «rabbi-tarfon» (¬marketExempt) (¬otherExempt) mixtureExempt ∧ ¬first «rabbi-tarfon» marketExempt (¬otherExempt) mixtureExempt ∧ ¬second «rabbi-tarfon» marketExempt (¬otherExempt) mixtureExempt := by
  unfold first second at *
  grind

end Talmud.TwoTitheSources
