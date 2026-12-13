import VerifiedTalmud.Catalog

namespace Talmud.WalletTravel
open Catalog
set_option autoImplicit false

def route (c d h : Prop) := ((d ↔ ¬c) ∧ (h ↔ c))

theorem exclusive (c d h : Prop) (x : route c d h) : (d ∨ h) ∧ ¬(d ∧ h) := by
  unfold route at *
  grind

theorem switch (c d h : Prop) (x : route c d h) : route (¬c) h d ∧ ¬route (¬c) d h := by
  unfold route at *
  grind

end Talmud.WalletTravel
