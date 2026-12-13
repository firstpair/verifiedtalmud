import VerifiedTalmud.Catalog

namespace Talmud.PublicRenunciation
open Catalog
set_option autoImplicit false

def route (p : Person) (s d : Prop) := p=«rav-nahman-b-yitzhak» ∧ s ∧ d

theorem alternative (s d : Prop) : ¬route «rav-nahman-b-yitzhak» s d ∧ d ↔ ¬s ∧ d := by
  unfold route at *
  grind

theorem options (s a b : Prop) : route «rav-nahman-b-yitzhak» s (a ∨ b) ↔ route «rav-nahman-b-yitzhak» s a ∨ route «rav-nahman-b-yitzhak» s b := by
  unfold route at *
  grind

end Talmud.PublicRenunciation
