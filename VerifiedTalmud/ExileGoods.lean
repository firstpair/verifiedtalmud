import VerifiedTalmud.Catalog

namespace Talmud.ExileGoods
open Catalog
set_option autoImplicit false

def setReady (p : Person) (l b r n : Nat) := p=«rav» ∧ n≤l ∧ n≤b ∧ n≤r

theorem limit (l b r n : Nat) : setReady «rav» l b r n ↔ n≤min l (min b r) := by
  unfold setReady at *
  grind

theorem more (l b r n k : Nat) (a : setReady «rav» l b r n) : setReady «rav» l b r (n+k) ↔ k≤min l (min b r)-n := by
  unfold setReady at *
  grind

end Talmud.ExileGoods
