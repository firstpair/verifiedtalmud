import VerifiedTalmud.Catalog

namespace Talmud.DepositCounterexample
open Catalog

/- SOURCE: Bava Metzia 62a:13–14.
MODELING: Abaye tests Safra’s correspondence in the direction from enforceability to restitution. Yosef’s deposit distinction excludes cases outside loan classification. No universal legal conclusion. -/

def counter (p : Person) (loan : Prop) (enforceable : Prop) (refundable : Prop) := p=«rav-safra» ∧ (loan ∧ enforceable ∧ ¬refundable)

theorem criterion (loan : Prop) (enforceable : Prop) (refundable : Prop) (h : enforceable ∧ ¬refundable) : counter «rav-safra» loan enforceable refundable ↔ loan := by
  unfold counter at *
  grind

theorem consequence (loan : Prop) (enforceable : Prop) (refundable : Prop) : (enforceable ∧ ¬refundable) ∧ ¬counter «rav-safra» loan enforceable refundable ↔ ¬loan ∧ enforceable ∧ ¬refundable := by
  unfold counter at *
  grind

end Talmud.DepositCounterexample
