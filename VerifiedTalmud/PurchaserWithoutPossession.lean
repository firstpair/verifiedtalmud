import VerifiedTalmud.Catalog

namespace Talmud.PurchaserWithoutPossession
open Catalog
set_option autoImplicit false

def succession (s b f : Nat) := (s<b ∧ b<f)

theorem absence (s b f : Nat) (x : succession s b f) : ¬∃ t, f≤t ∧ t<b := by
  unfold succession at *
  grind

theorem delay (s b f : Nat) (x : succession s b f) : 2 ≤ f-s ∧ f-s=(b-s)+(f-b) := by
  unfold succession at *
  grind

end Talmud.PurchaserWithoutPossession
