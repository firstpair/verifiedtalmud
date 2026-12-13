import VerifiedTalmud.Catalog

namespace Talmud.BrinePermission
open Catalog

/- SOURCE: Avodah Zarah 40a:7.
MODELING: Compare the narrow transmission through Pappi to Ashi’s report through Pappa for the same shipment. -/

def narrow (p : Person) (brine : Prop) (body : Prop) := p=«rav-pappi» ∧ brine ∧ ¬body

def broad (p : Person) (brine : Prop) (body : Prop) := p=«rav-pappa» ∧ brine ∧ body

theorem commonContent (brine : Prop) (body : Prop) : narrow «rav-pappi» brine body ∨ broad «rav-pappa» brine body ↔ brine := by
  unfold narrow broad at *
  grind

theorem diagnosticRuling (brine : Prop) (body : Prop) : brine → (narrow «rav-pappi» brine body ↔ ¬broad «rav-pappa» brine body) := by
  unfold narrow broad at *
  grind

end Talmud.BrinePermission
