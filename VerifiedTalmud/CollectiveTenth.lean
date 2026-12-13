import VerifiedTalmud.Catalog

namespace Talmud.CollectiveTenth
open Catalog
set_option autoImplicit false

def poolingQuestion (p : Person) (a b : Nat) := p=«abaye» ∧ ((a+b)/10=a/10+b/10)

theorem carry (a b : Nat) : poolingQuestion «abaye» a b ↔ a % 10 + b % 10 < 10 := by
  unfold poolingQuestion at *
  grind

theorem limit (a b : Nat) (h : ¬ poolingQuestion «abaye» a b) : (a+b)/10=a/10+b/10+1 ∧ ¬ poolingQuestion «abaye» b a := by
  unfold poolingQuestion at *
  grind

end Talmud.CollectiveTenth
