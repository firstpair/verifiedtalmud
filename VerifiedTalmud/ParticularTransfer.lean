import VerifiedTalmud.Catalog

namespace Talmud.ParticularTransfer
open Catalog

/- SOURCE: Bava Batra 76b:6–7.
MODELING: Ashi isolates an instruction to pull from a general invitation to take possession. Test sufficiency of delivery by a different valid method under strict and illustrative instructions. -/

def particularTransfer (p : Person) (specified : Prop) (strict : Prop) (delivered : Prop) := p=«rav-ashi» ∧ (delivered ∧ ¬(specified ∧ strict))

theorem criterion (specified : Prop) (delivered : Prop) : particularTransfer «rav-ashi» specified False delivered ∧ ¬particularTransfer «rav-ashi» specified True delivered ↔ specified ∧ delivered := by
  unfold particularTransfer at *
  grind

theorem consequence (specified : Prop) (strict : Prop) (delivered : Prop) (d : delivered) : ¬particularTransfer «rav-ashi» specified strict delivered ↔ specified ∧ strict := by
  unfold particularTransfer at *
  grind

end Talmud.ParticularTransfer
