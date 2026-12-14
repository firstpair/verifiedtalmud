import VerifiedTalmud.Catalog

namespace Talmud.WearingAndHolding
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:3:13.
MODELING: Formalize Zeira's reconciliation by assigning distinct permission results to the two ability classes. Keep open which class goes with which ruling. -/

def split (p : Person) (canWear : Prop) (allowed : Prop) := p=«rav-zera» ∧ (allowed ↔ canWear)

def reverseCase (canWear : Prop) (allowed : Prop) := allowed ↔ ¬canWear

theorem noCommonPermission (canWear : Prop) (allowed : Prop) : split «rav-zera» canWear allowed ↔ ¬reverseCase canWear allowed := by
  unfold split reverseCase at *
  grind

theorem distinguishingObservations (canWear : Prop) (allowed : Prop) : split «rav-zera» canWear allowed → ∀ b : Prop, split «rav-zera» b (¬allowed) → b≠canWear := by
  unfold split at *
  grind

end Talmud.WearingAndHolding
