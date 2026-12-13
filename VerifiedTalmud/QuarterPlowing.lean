import VerifiedTalmud.Catalog

namespace Talmud.QuarterPlowing
open Catalog
set_option autoImplicit false

def plowing (p : Person) (n q : Nat) := p=«abba-shaul» ∧ 0<n ∨ p=«rabbi-yose-b-chalafta» ∧ q≤n

theorem dispute (n q : Nat) : (plowing «abba-shaul» n q ∧ ¬plowing «rabbi-yose-b-chalafta» n q) ↔ 0<n ∧ n<q := by
  have distinct : «abba-shaul» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold plowing at *
  grind

theorem remaining (n q k : Nat) (x : plowing «abba-shaul» n q) (y : ¬plowing «rabbi-yose-b-chalafta» n q) : (plowing «rabbi-yose-b-chalafta» (n+k) q ↔ q-n≤k) ∧ plowing «abba-shaul» (n+k) q := by
  have distinct : «abba-shaul» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold plowing at *
  grind

end Talmud.QuarterPlowing
