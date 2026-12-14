import VerifiedTalmud.Catalog

namespace Talmud.RetroactivePartition
open Catalog
set_option autoImplicit false

def period (p : Person) (s t d : Nat) (i : Prop) := p=«rabbi-akiva» ∧ (d≤s ∧ (i ↔ d≤t ∧ t<s))

theorem earlier (s t d : Nat) (i : Prop) (x : period «rabbi-akiva» s t d i) (h : i) : d<s ∧ s-t≤s-d ∧ 0<s-t := by
  unfold period at *
  grind

theorem intermediate (s t u d : Nat) (i j : Prop) (x : period «rabbi-akiva» s t d i) (y : period «rabbi-akiva» s u d j) (h : i) (k : t≤u ∧ ¬j) : s≤u ∧ s-t≤u-t := by
  unfold period at *
  grind

end Talmud.RetroactivePartition
