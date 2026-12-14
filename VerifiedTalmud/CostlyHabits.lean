import VerifiedTalmud.Catalog

namespace Talmud.CostlyHabits
open Catalog

/- SOURCE: Chullin 84b:3.
MODELING: Use an additive accounting interpretation of Yohanan's ironic example. Expenses for the specified linen and glass are distinct from losses on unsupervised work. No costs are supplied by the text. -/

def spent (p : Person) (estate : Nat) (linen : Nat) (glass : Nat) (loss : Nat) := p=«rabbi-yochanan-b-napacha» ∧ estate≤linen+glass+loss

def firstTwo (estate : Nat) (linen : Nat) (glass : Nat) := linen+glass<estate

theorem marginalLoss (estate : Nat) (linen : Nat) (glass : Nat) (loss : Nat) : firstTwo estate linen glass → (spent «rabbi-yochanan-b-napacha» estate linen glass loss ↔ estate-(linen+glass)≤loss) := by
  unfold spent firstTwo at *
  grind

theorem substitution (estate : Nat) (linen : Nat) (glass : Nat) (loss : Nat) : ∀ d : Nat, d≤glass → (spent «rabbi-yochanan-b-napacha» estate linen glass loss ↔ spent «rabbi-yochanan-b-napacha» estate (linen+d) (glass-d) loss) := by
  unfold spent at *
  grind

end Talmud.CostlyHabits
