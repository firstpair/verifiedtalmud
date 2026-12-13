import VerifiedTalmud.Catalog

namespace Talmud.ThirteenVisits
open Catalog
set_option autoImplicit false

def requests (p : Person) (e : Prop) (n : Nat) := p=«rav» ∧ (n≤3 ∨ (e ∧ n≤13))

theorem extra (n : Nat) : (requests «rav» True n ∧ ¬ requests «rav» False n) ↔ 4≤n ∧ n≤13 := by
  unfold requests at *
  grind

theorem remaining (n : Nat) (x : requests «rav» False n) : 10≤13-n ∧ (13-n=10 ↔ n=3) := by
  unfold requests at *
  grind

end Talmud.ThirteenVisits
