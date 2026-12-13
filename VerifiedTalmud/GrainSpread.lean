import VerifiedTalmud.Catalog

namespace Talmud.GrainSpread
open Catalog

/- SOURCE: Pesachim 48a:15–17.
MODELING: Use Pappa’s reconciliation of Ishmael’s wheat and barley quantities, retaining the low-grade amount as denominator. Assume equal numbers of independent batches of each grain. -/

def wheat (p : Person) (n good poor : Nat) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ good=2*n ∧ poor=3*n
def barley (p : Person) (n good poor : Nat) := p=«rabbi-yishmael-b-yohanan-b-berokah» ∧ good=3*n ∧ poor=4*n

theorem absoluteGap (n a b c d : Nat) (w : wheat «rabbi-yishmael-b-yohanan-b-berokah» n a b) (k : barley «rabbi-yishmael-b-yohanan-b-berokah» n c d) : b-a=d-c := by
  unfold wheat barley at *
  grind

theorem relativeGap (n a b c d : Nat) (w : wheat «rabbi-yishmael-b-yohanan-b-berokah» (4*n) a b) (k : barley «rabbi-yishmael-b-yohanan-b-berokah» (3*n) c d) : b=d ∧ c=a+n := by
  unfold wheat barley at *
  grind

end Talmud.GrainSpread
