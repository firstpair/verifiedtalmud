import VerifiedTalmud.Catalog

namespace Talmud.HundredDayLoss
open Catalog
set_option autoImplicit false

def lost (p : Person) (n : Nat) := if p=«rabbi-eliezer-b-hyrcanus» then 30*n else 100*n

theorem saved (n : Nat) : 100*n-lost «rabbi-eliezer-b-hyrcanus» n=70*n := by
  unfold lost at *
  grind

theorem compare (n m : Nat) : lost «rabbi-eliezer-b-hyrcanus» n < 100*m ↔ 3*n<10*m := by
  unfold lost at *
  grind

end Talmud.HundredDayLoss
