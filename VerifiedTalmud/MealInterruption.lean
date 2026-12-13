import VerifiedTalmud.Catalog

namespace Talmud.MealInterruption
open Catalog
set_option autoImplicit false

def interrupt (p : Person) (m t : Nat) := p=«rav-safra» ∧ t≤m

theorem window (m t k : Nat) (h : ¬interrupt «rav-safra» m t) : interrupt «rav-safra» (m+k) t ↔ t-m≤k := by
  unfold interrupt at *
  grind

theorem recover (m n t : Nat) (x : ¬interrupt «rav-safra» m t) (y : interrupt «rav-safra» n t) : n>m ∧ n-m≥t-m := by
  unfold interrupt at *
  grind

end Talmud.MealInterruption
