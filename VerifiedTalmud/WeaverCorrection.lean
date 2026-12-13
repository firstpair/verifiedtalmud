import VerifiedTalmud.Catalog

namespace Talmud.WeaverCorrection
open Catalog

/- SOURCE: Shabbat 93b:6.
MODELING: Nahman reverses the two decisions for carrying a weaver’s reed in pairs. Each variable denotes liability under the specified opinion. -/

def initial (general : Prop) (shimon : Prop) := ¬general ∧ shimon

def corrected (p : Person) (general : Prop) (shimon : Prop) := p=«rav-nachman-b-yaakov» ∧ general ∧ ¬shimon

theorem disputeInvariant (general : Prop) (shimon : Prop) : initial general shimon ∨ corrected «rav-nachman-b-yaakov» general shimon ↔ ¬(general ↔ shimon) := by
  unfold initial corrected at *
  grind

theorem assignmentTest (general : Prop) (shimon : Prop) : initial general shimon ∨ corrected «rav-nachman-b-yaakov» general shimon → (general ↔ corrected «rav-nachman-b-yaakov» general shimon) := by
  unfold initial corrected at *
  grind

end Talmud.WeaverCorrection
