import VerifiedTalmud.Catalog

namespace Talmud.UnequalExposure
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 5:6:5.
MODELING: Eleazar’s concern at accepting gains after his exposure to losses ended. Variables describe exposure, not realized amounts. -/

def concern (p : Person) (gain : Prop) (loss : Prop) := p=«rabbi-elazar-b-pedat» ∧ gain ∧ ¬loss

def balanced (gain : Prop) (loss : Prop) := (gain ↔ loss)

theorem classification (gain : Prop) (loss : Prop) : ¬balanced gain loss → (concern «rabbi-elazar-b-pedat» gain loss ↔ ¬concern «rabbi-elazar-b-pedat» loss gain) := by
  unfold concern balanced at *
  grind

theorem lateOffer (gain : Prop) (loss : Prop) : ¬loss → (concern «rabbi-elazar-b-pedat» gain loss ↔ gain) := by
  unfold concern at *
  grind

end Talmud.UnequalExposure
