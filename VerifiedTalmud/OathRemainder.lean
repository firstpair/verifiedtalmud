import VerifiedTalmud.Catalog

namespace Talmud.OathRemainder
open Catalog

/- SOURCE: Bava Metzia 98a:1.
MODELING: For positive multiples of Rava’s hundred-unit example assume the same partial admission and inability to swear concerning the remainder. Track only the balance after the admitted half is paid. -/

def due (p : Person) (units paid balance : Nat) :=
 p=rava ∧ units>0 ∧ paid=50*units ∧ paid+balance=100*units

theorem secondHalf (n a b : Nat) (h : due rava n a b) : a=b ∧ 0<b := by
  unfold due at *
  grind

theorem count (n a b : Nat) (h : due rava n a b) : b/50=n := by
  unfold due at *
  grind

end Talmud.OathRemainder
