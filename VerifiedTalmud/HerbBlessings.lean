import VerifiedTalmud.Catalog

namespace Talmud.HerbBlessings
open Catalog
set_option autoImplicit false

def ground (p : Person) (h b g : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬h ∧ ¬b ∧ g)

theorem herb (h b : Prop) : (¬b ∧ ¬ground «rabbi-yehudah-b-ilai» h b True) ↔ h ∧ ¬b := by
  unfold ground at *
  grind

theorem bread (h g : Prop) (x : ground «rabbi-yehudah-b-ilai» h False g) : ¬ground «rabbi-yehudah-b-ilai» h True g ∧ ¬ground «rabbi-yehudah-b-ilai» True False g ∧ g := by
  unfold ground at *
  grind

end Talmud.HerbBlessings
