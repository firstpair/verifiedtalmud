import VerifiedTalmud.Catalog

namespace Talmud.CongregationSets
open Catalog
set_option autoImplicit false

def groups (p : Person) (a b c g : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a+b+c+g=4 ∧ a≤1 ∧ b≤1 ∧ c≤1 ∧ g≤1)

theorem required (a b c g : Nat) (x : groups «rabbi-yehudah-b-ilai» a b c g) : g=1 ∧ a+b+c=3 := by
  unfold groups at *
  grind

theorem remove (a b c g : Nat) (x : groups «rabbi-yehudah-b-ilai» a b c g) : a=b ∧ b=c ∧ c=g ∧ ¬groups «rabbi-yehudah-b-ilai» a b c 0 := by
  unfold groups at *
  grind

end Talmud.CongregationSets
