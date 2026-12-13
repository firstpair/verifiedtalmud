import VerifiedTalmud.Catalog

namespace Talmud.AdvanceZakhor
open Catalog
set_option autoImplicit false

def previous (speaker : Person) (z p : Nat) := speaker=«rav» ∧ (z+7=p)

theorem unique (z p : Nat) (h : previous «rav» z p) : z<p ∧ z=p-7 ∧ ¬ previous «rav» p p := by
  unfold previous at *
  grind

theorem other (z p q : Nat) (h : previous «rav» z p) (k : previous «rav» q p) : q=z ∧ ¬ previous «rav» (q+7) p := by
  unfold previous at *
  grind

end Talmud.AdvanceZakhor
