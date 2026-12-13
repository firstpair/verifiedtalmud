import VerifiedTalmud.Catalog

namespace Talmud.DailyFires
open Catalog
set_option autoImplicit false

def fires (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ a=2 ∧ b=3 ∨ p=«rabbi-yose-b-chalafta» ∧ a=3 ∧ b=4

theorem shift (a b c d : Nat) (x : fires «rabbi-yehudah-b-ilai» a b) (y : fires «rabbi-yose-b-chalafta» c d) : b=c ∧ b-a=d-c ∧ d=b+1 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold fires at *
  grind

theorem series (a b c d m n : Nat) (x : fires «rabbi-yehudah-b-ilai» a b) (y : fires «rabbi-yose-b-chalafta» c d) : m*c+n*d=m*a+n*b+(m+n) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold fires at *
  grind

end Talmud.DailyFires
