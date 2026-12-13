import VerifiedTalmud.Catalog

namespace Talmud.EquivalentStone
open Catalog
set_option autoImplicit false

def criterion (p : Person) (a b : Nat) (d : Prop) := p=«abaye» ∧ (a=b ∧ d)

theorem chain (a b c : Nat) (d : Prop) (x : criterion «abaye» a b d) (y : criterion «abaye» b c True) : a=c ∧ ¬criterion «abaye» a c False := by
  unfold criterion at *
  grind

theorem altered (a b : Nat) (d : Prop) (x : a≠b) (h : criterion «abaye» (a+1) b d) : b>a ∧ ¬criterion «abaye» a b d := by
  unfold criterion at *
  grind

end Talmud.EquivalentStone
