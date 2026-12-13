import VerifiedTalmud.Catalog

namespace Talmud.CumulativeCounts
open Catalog
set_option autoImplicit false

def counts (p : Person) (m s : Prop) (n : Nat) := p=«rav» ∧ ((m ∨ s) → n=2) ∧ (¬m ∧ ¬s → n=1)

theorem difference (s : Prop) (a b : Nat) (x : counts «rav» True s a) (y : counts «rav» False s b) : (a=b ↔ s) ∧ (a=b+1 ↔ ¬s) := by
  unfold counts at *
  grind

theorem recover (m s : Prop) (n : Nat) (x : counts «rav» m s n) : (n=1 ↔ ¬m ∧ ¬s) ∧ n≤2 := by
  unfold counts at *
  by_cases m <;> by_cases s <;> grind

end Talmud.CumulativeCounts
