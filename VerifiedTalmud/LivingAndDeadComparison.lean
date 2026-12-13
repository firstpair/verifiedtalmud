import VerifiedTalmud.Catalog

namespace Talmud.LivingAndDeadComparison
open Catalog

/- SOURCE: Shabbat 30a:3.
MODELING: Formalize the apparent internal contradiction raised against Solomon under a uniform ranking assumption. Compare the general praise with the concrete dog and lion comparison. No resolution beyond this passage assumed. -/

def general (p : Person) (living : Nat) (dead : Nat) := p=«king-solomon» ∧ living<dead

def specific (p : Person) (dog : Nat) (lion : Nat) := p=«king-solomon» ∧ lion<dog

def anchors (living : Nat) (dead : Nat) (dog : Nat) (lion : Nat) := dog≤living ∧ dead≤lion

theorem contradictionUnderBounds (living : Nat) (dead : Nat) (dog : Nat) (lion : Nat) : anchors living dead dog lion → general «king-solomon» living dead → ¬specific «king-solomon» dog lion := by
  unfold general specific anchors at *
  grind

theorem requiredException (living : Nat) (dead : Nat) (dog : Nat) (lion : Nat) : general «king-solomon» living dead → specific «king-solomon» dog lion → dog≤living → dead-lion≥dead-living+1 := by
  unfold general specific at *
  grind

end Talmud.LivingAndDeadComparison
