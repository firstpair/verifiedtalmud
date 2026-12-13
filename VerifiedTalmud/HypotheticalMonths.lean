import VerifiedTalmud.Catalog

namespace Talmud.HypotheticalMonths
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:10.
MODELING: Rabbi’s and Rav’s historical denials stand apart from a conditional formulation in a Mishnah. Treat result as an arbitrary consequence. -/

def first (p : Person) (nisan : Prop) := p=rabi ∧ ¬nisan

def second (p : Person) (tishri : Prop) := p=rav ∧ ¬tishri

theorem noContradiction (nisan : Prop) (tishri : Prop) (result : Prop) : first rabi nisan → second rav tishri → (nisan ∨ tishri → result) := by
  unfold first second at *
  grind

theorem converseError (nisan : Prop) (tishri : Prop) (result : Prop) : first rabi nisan → second rav tishri → (nisan → result) ∧ (tishri → result) ∧ ¬(nisan ∨ tishri) := by
  unfold first second at *
  grind

end Talmud.HypotheticalMonths
