import VerifiedTalmud.Catalog

namespace Talmud.CombiningCosts
open Catalog
set_option autoImplicit false

/- The predicate tests one purchase for a genuine mixture. -/
def pooled (p : Person) (ordinary tithe price : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ 0 < ordinary ∧ 0 < tithe ∧ price = ordinary + tithe

theorem budget (u price : Nat) :
    (∃ t, pooled «rabbi-yochanan-b-napacha» u t price) ↔ 0 < u ∧ u < price := by
  constructor
  · rintro ⟨t,_,a,b,e⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨price-u,rfl,a,by omega,by omega⟩

theorem allocation (u t : Nat) (a : 0 < u) (b : 0 < t) :
    pooled «rabbi-yochanan-b-napacha» u t (u+t) ∧
    ¬pooled «rabbi-yochanan-b-napacha» u 0 u := by simp [pooled,a,b]

end Talmud.CombiningCosts
