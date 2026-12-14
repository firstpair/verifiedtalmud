import VerifiedTalmud.Catalog

namespace Talmud.OlivePassOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (a b c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a<b ∧ b<c)

theorem distinct (a b c : Nat) (x : order «rabbi-yehudah-b-ilai» a b c) : a+2≤c ∧ ¬order «rabbi-yehudah-b-ilai» c b a := by
  unfold order at *
  grind

theorem tight (a b c : Nat) (x : order «rabbi-yehudah-b-ilai» a b c) (k : c=a+2) : b=a+1 ∧ c=b+1 := by
  unfold order at *
  grind

end Talmud.OlivePassOrder
