import VerifiedTalmud.Catalog

namespace Talmud.KnownLocally
open Catalog

/- SOURCE: Nedarim 62a:11.
MODELING: Rava distinguishes known and unknown audiences in the question of self-praise. Consider only the proposed contextual constraint. -/

def reading (p : Person) (known : Prop) (praises : Prop) (allowed : Prop) := p=rava ∧ (known → praises → ¬allowed) ∧ (¬known → praises → allowed)

theorem inferAudience (known : Prop) (praises : Prop) (allowed : Prop) : reading rava known praises allowed → praises → (allowed ↔ ¬known) := by
  unfold reading at *
  grind

theorem noBlanketRule (known : Prop) (praises : Prop) (allowed : Prop) : praises → reading rava known praises allowed → ¬reading rava (¬known) praises allowed := by
  unfold reading
  intro hp h a
  by_cases hk : known <;> grind

end Talmud.KnownLocally
