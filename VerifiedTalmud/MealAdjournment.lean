import VerifiedTalmud.Catalog

namespace Talmud.MealAdjournment
open Catalog
set_option autoImplicit false

def sitting (p : Person) (s m n : Nat) := p=«rav-sheshet» ∧ (s≤m ∧ s+n=m)

theorem limit (s m n : Nat) (h : sitting «rav-sheshet» s m n) : n≤m ∧ (n=m ↔ s=0) := by
  unfold sitting at *
  grind

theorem delay (s m n d : Nat) (h : sitting «rav-sheshet» s m n) : (sitting «rav-sheshet» (s+d) m (n-d) ↔ d≤n) ∧ (sitting «rav-sheshet» (s+d) m n ↔ d=0) := by
  unfold sitting at *
  grind

end Talmud.MealAdjournment
