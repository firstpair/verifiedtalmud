import VerifiedTalmud.Catalog

namespace Talmud.RoadsideChoice
open Catalog
set_option autoImplicit false

def reverseChoice (p : Person) (a b : Nat) := p=«rabbi-shimon-b-lakish» ∧ (b<a)

theorem chain (a b c : Nat) (x : reverseChoice «rabbi-shimon-b-lakish» a b) (y : reverseChoice «rabbi-shimon-b-lakish» b c) : reverseChoice «rabbi-shimon-b-lakish» a c ∧ ¬reverseChoice «rabbi-shimon-b-lakish» c a := by
  unfold reverseChoice at *
  grind

theorem tie (a b : Nat) : (¬reverseChoice «rabbi-shimon-b-lakish» a b ∧ ¬reverseChoice «rabbi-shimon-b-lakish» b a) ↔ a=b := by
  unfold reverseChoice at *
  grind

end Talmud.RoadsideChoice
