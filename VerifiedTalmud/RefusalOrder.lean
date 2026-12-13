import VerifiedTalmud.Catalog

namespace Talmud.RefusalOrder
open Catalog
set_option autoImplicit false

def preferred (p : Person) (she he shoe spit last : Nat) :=
  p = «rav-yehudah-b-yechezkel» ∧ she < he ∧ he < shoe ∧ shoe < spit ∧ spit < last

theorem room (a b c d e : Nat) (h : preferred «rav-yehudah-b-yechezkel» a b c d e) : a+4≤e ∧ ¬preferred «rav-yehudah-b-yechezkel» a b d c e := by
  unfold preferred at *
  grind

theorem tight (a b c d e : Nat) (h : preferred «rav-yehudah-b-yechezkel» a b c d e) (k : e≤a+4) :
    b=a+1 ∧ c=a+2 ∧ d=a+3 := by
  unfold preferred at *
  grind

end Talmud.RefusalOrder
