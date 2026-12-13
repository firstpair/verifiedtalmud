import VerifiedTalmud.Catalog

namespace Talmud.AramaicPrayer
open Catalog
set_option autoImplicit false

def obstacle (p : Person) (a n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ n)

theorem exception (a n : Prop) (x : a) : (¬ obstacle «rabbi-yochanan-b-napacha» a n ↔ ¬n) ∧ obstacle «rabbi-yochanan-b-napacha» a True := by
  unfold obstacle at *
  grind

theorem equivalent (n : Prop) : (obstacle «rabbi-yochanan-b-napacha» True n ↔ obstacle «rabbi-yochanan-b-napacha» False n) ↔ ¬n := by
  unfold obstacle at *
  grind

end Talmud.AramaicPrayer
