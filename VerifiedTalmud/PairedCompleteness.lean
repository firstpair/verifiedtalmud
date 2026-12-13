import VerifiedTalmud.Catalog

namespace Talmud.PairedCompleteness
open Catalog
set_option autoImplicit false

def completePair (p : Person) (a b c d : Nat) := p=«rabbi-shimon-b-lakish» ∧ (0<a ∧ 0<c ∧ b=a ∧ d=c)

theorem sufficient (a b c d : Nat) (h : completePair «rabbi-shimon-b-lakish» a b c d) : a<2*b ∧ c<2*d := by
  unfold completePair at *
  grind

theorem failure : (3<2*2 ∧ 5<2*3) ∧ ¬completePair «rabbi-shimon-b-lakish» 3 2 5 3 := by
  unfold completePair at *
  grind

end Talmud.PairedCompleteness
