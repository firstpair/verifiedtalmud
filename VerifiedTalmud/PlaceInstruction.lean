import VerifiedTalmud.Catalog

namespace Talmud.PlaceInstruction
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:3:1–2.
MODELING: Fix consent and an authorized agent. An exclusive instruction entails designation. A mere description counts as neither. -/

def valid (p : Person) (exclusive same : Prop) := p=«rabbi-elazar-b-pedat» ∧ (exclusive → same)
def standard (designated same : Prop) := designated → same

theorem gap (x d s : Prop) : valid «rabbi-elazar-b-pedat» x s ∧ ¬standard d s ↔ d ∧ ¬x ∧ ¬s := by
  unfold valid standard at *
  grind

theorem extendsRule (x d s : Prop) (h : x → d) (k : standard d s) : valid «rabbi-elazar-b-pedat» x s := by
  unfold valid standard at *
  grind

end Talmud.PlaceInstruction
