import VerifiedTalmud.Catalog

namespace Talmud.FuneralPurpose
open Catalog
set_option autoImplicit false

def rows (p : Person) (h i r j : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((r ↔ h) ∧ (j ↔ ¬i))

theorem switch (h i r j : Prop) (x : rows «rabbi-yehudah-b-ilai» h i r j) : (¬(r ↔ j) ↔ (h ↔ i)) := by
  unfold rows at *
  grind

theorem sameDuty (h i : Prop) : (rows «rabbi-yehudah-b-ilai» h i True True ∨ rows «rabbi-yehudah-b-ilai» h i False False) ↔ (h ↔ ¬i) := by
  unfold rows at *
  grind

end Talmud.FuneralPurpose
