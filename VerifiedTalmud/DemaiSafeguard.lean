import VerifiedTalmud.Catalog

namespace Talmud.DemaiSafeguard
open Catalog

/- SOURCE: Chullin 6a:13.
MODELING: Zeira’s stronger-case inference on absence of mishaps. Decree means a ban covering this exact mixture. -/

def protection (p : Person) (animals : Prop) (righteous : Prop) (decree : Prop) (ate : Prop) := p=«rav-zera» ∧ (animals → righteous) ∧ (righteous → decree → ¬ate)

theorem observedConsumption (animals : Prop) (righteous : Prop) (decree : Prop) (ate : Prop) : protection «rav-zera» animals righteous decree ate → animals → ate → ¬decree := by
  unfold protection at *
  grind

theorem pressureOnPremises (animals : Prop) (righteous : Prop) (decree : Prop) (ate : Prop) : protection «rav-zera» animals righteous decree ate → decree → ate → ¬righteous ∧ ¬animals := by
  unfold protection at *
  grind

end Talmud.DemaiSafeguard
