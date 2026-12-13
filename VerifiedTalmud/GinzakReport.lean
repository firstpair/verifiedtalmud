import VerifiedTalmud.Catalog

namespace Talmud.GinzakReport
open Catalog
set_option autoImplicit false

/- Keep the existence of an attribution distinct from its truth,
   and a contrary view distinct from a denial of the attribution. -/
def report (via source : Person) (told authentic permitted : Prop) :=
  via = «benjamin-from-ginzak» ∧ source = «rav» ∧ told ∧ (authentic → permitted)

theorem trust_needed (a : Prop) :
    (∀ p, report «benjamin-from-ginzak» «rav» True a p → p) ↔ a := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro h
    exact f False ⟨rfl,rfl,trivial,h⟩
  · exact fun h _ r => r.2.2.2 h

theorem disagreement (other : Prop) (negative : ¬other) :
    ∃ p, report «benjamin-from-ginzak» «rav» True True p ∧ ¬(other ↔ p) :=
  ⟨True,⟨rfl,rfl,trivial,fun _ => trivial⟩,fun e => negative (e.mpr trivial)⟩

theorem true_without_attribution (p : Prop) (hp : p) :
    report «benjamin-from-ginzak» «rav» True True p ∧
    report «benjamin-from-ginzak» «rav» True False p :=
  ⟨⟨rfl,rfl,trivial,fun _ => hp⟩,⟨rfl,rfl,trivial,fun _ => hp⟩⟩

end Talmud.GinzakReport
