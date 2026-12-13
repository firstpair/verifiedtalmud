import VerifiedTalmud.Catalog

namespace Talmud.PassoverSale
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:7:2.
MODELING: Use the explicit pre-Passover baraita dispute rather than resolve the inconsistent introductory attribution. Compare immediate sale with waiting for a blemish. -/

def sale (p : Person) (before blemish : Prop) := before ∧ (p=«shimon-bar-yochai» ∨ blemish)
def waiting (before blemish : Prop) := before ∧ blemish

theorem gap (b x : Prop) : sale «shimon-bar-yochai» b x ∧ ¬waiting b x ↔ b ∧ ¬x := by
  unfold sale waiting at *
  grind

theorem agree (b x : Prop) : (sale «shimon-bar-yochai» b x ↔ waiting b x) ↔ (b → x) := by
  unfold sale waiting at *
  grind

end Talmud.PassoverSale
