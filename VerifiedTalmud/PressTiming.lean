import VerifiedTalmud.Catalog

namespace Talmud.PressTiming
open Catalog
set_option autoImplicit false

def release (p : Person) (home prior : Prop) :=
  home ∨ (p = «rabbi-yehudah-b-ilai» ∧ prior)

theorem priorOnly (h r : Prop) : (release «rabbi-yehudah-b-ilai» h r ∧ ¬release «rabbi-yehudah-b-ilai» h False) ↔ ¬h ∧ r := by
  unfold release at *
  grind

theorem switch (r : Prop) : (release «rabbi-yehudah-b-ilai» True r ↔ release «rabbi-yehudah-b-ilai» False r) ↔ r := by
  unfold release at *
  grind

end Talmud.PressTiming
