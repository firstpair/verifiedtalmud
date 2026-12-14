import VerifiedTalmud.Catalog

namespace Talmud.RemovalInMixture
open Catalog
set_option autoImplicit false

def preserves (p : Person) (d h m : Prop) := p=«rabbi-yirmeyah» ∧ (d ∧ ¬h ∧ (d → m))

theorem host (d h m : Prop) (x : preserves «rabbi-yirmeyah» d h m) : m ∧ m≠h := by
  unfold preserves at *
  grind

theorem conflict (d h m : Prop) (x : m ↔ h) : ¬preserves «rabbi-yirmeyah» d h m ∧ ¬preserves «rabbi-yirmeyah» d h h := by
  unfold preserves at *
  grind

end Talmud.RemovalInMixture
