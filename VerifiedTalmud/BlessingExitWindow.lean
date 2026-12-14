import VerifiedTalmud.Catalog

namespace Talmud.BlessingExitWindow
open Catalog
set_option autoImplicit false

def opportunity (p : Person) (e b t : Nat) (g : Prop) := p=«rabbi-yirmeyah» ∧ (e+b≤t ∨ g ∧ b≤t)

theorem newCase (e b t : Nat) (g : Prop) : (opportunity «rabbi-yirmeyah» e b t g ∧ e+b>t) ↔ g ∧ b≤t ∧ t-b<e := by
  unfold opportunity at *
  grind

theorem robust (e b t : Nat) : (opportunity «rabbi-yirmeyah» e b t True ↔ opportunity «rabbi-yirmeyah» e b t False) ↔ (t<b ∨ e+b≤t) := by
  unfold opportunity at *
  grind

end Talmud.BlessingExitWindow
