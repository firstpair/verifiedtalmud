import VerifiedTalmud.Catalog

namespace Talmud.CanopyComparisons
open Catalog

/- SOURCE: Nedarim 50b:10.
MODELING: Join Bar Kappara's two comparisons as an abstract ordered model of reward. Assume the first comparison concerns the same earthly baseline as the second and take both increases strictly. No actual valuation of future reward follows. -/

def chain (p : Person) (present : Nat) (obedient : Nat) (future : Nat) := p=«bar-kappara» ∧ present<obedient ∧ obedient<future

theorem roomForIntermediateReward (present : Nat) (obedient : Nat) (future : Nat) : chain «bar-kappara» present obedient future → present+2≤future := by
  unfold chain at *
  grind

theorem minimumSpread (present : Nat) (obedient : Nat) (future : Nat) : chain «bar-kappara» present obedient future → future=present+2 → obedient=present+1 := by
  unfold chain at *
  grind

end Talmud.CanopyComparisons
