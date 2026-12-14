import VerifiedTalmud.Catalog

namespace Talmud.ReversedInclusion
open Catalog

/- SOURCE: Zevachim 102a:22–24.
MODELING: Sheshet reverses which class needs inclusion while Ashi retains the wording. Compare the starting hypotheses on entitlement to a share before the additional teaching, without supplying the unfinished rationale. -/

def original (p : Person) (permanent : Prop) (temporary : Prop) := p=«rav-ashi» ∧ permanent ∧ ¬temporary

def reversal (p : Person) (permanent : Prop) (temporary : Prop) := p=«rav-sheshet» ∧ temporary ∧ ¬permanent

theorem opposingBaselines (permanent : Prop) (temporary : Prop) : original «rav-ashi» permanent temporary ∨ reversal «rav-sheshet» permanent temporary ↔ ¬(permanent ↔ temporary) := by
  unfold original reversal at *
  grind

theorem commonDestination  : ∀ a b : Prop, (∀ x y : Prop, original «rav-ashi» x y ∨ reversal «rav-sheshet» x y → (x → a) ∧ (y → b)) → a ∧ b := by
  unfold original reversal
  intro a b h
  have hh := h True False
  have hk := h False True
  grind

end Talmud.ReversedInclusion
