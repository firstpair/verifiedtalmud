import VerifiedTalmud.Catalog

namespace Talmud.PublicMotive
open Catalog
set_option autoImplicit false

def publicCase (p : Person) (m : Prop) (n : Nat) := p=«rabbi-yonah» ∧ (m ∧ 10≤n)

theorem count (m : Prop) (n : Nat) (x : 10≤n) : (¬ publicCase «rabbi-yonah» m n ↔ ¬m) ∧ ¬ publicCase «rabbi-yonah» False (n+n) := by
  unfold publicCase at *
  grind

theorem threshold (m : Prop) (n k : Nat) (x : n<10) : publicCase «rabbi-yonah» m (n+k) ↔ m ∧ 10-n≤k := by
  unfold publicCase at *
  grind

end Talmud.PublicMotive
