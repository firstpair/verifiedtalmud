import VerifiedTalmud.Catalog

namespace Talmud.SealedDuration
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:5:1.
MODELING: Represent two independent estimates in common units. Test announced absence, ignoring special road conditions. -/

def concern (p : Person) (t opening sealing drying : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ opening+sealing+drying≤t

theorem residual (t o s d : Nat) (h : o+s≤t) : concern «rabban-shimon-b-gamliel-(ii)» t o s d ↔ d≤t-(o+s) := by
  unfold concern at *
  grind

theorem gap (u o s d : Nat) : (∃ t, u≤t ∧ ¬concern «rabban-shimon-b-gamliel-(ii)» t o s d) ↔ u<o+s+d := by
  simp [concern]
  grind

end Talmud.SealedDuration
