import VerifiedTalmud.Catalog

namespace Talmud.TwoAnatomicalClasses
open Catalog

/- SOURCE: Chullin 45a:15.
MODELING: In the terminology transmitted from Bar Kappara model the transition at the start of extension as a cut in an ordered coordinate. Take the transition point in the second category without giving physical coordinates. -/

def cranial (p : Person) (position : Nat) (boundary : Nat) := p=«bar-kappara» ∧ position<boundary

def spinal (p : Person) (position : Nat) (boundary : Nat) := p=«bar-kappara» ∧ boundary≤position

theorem noBackwardSwitch (position : Nat) (boundary : Nat) : spinal «bar-kappara» position boundary → ∀ n : Nat, ¬cranial «bar-kappara» (position+n) boundary := by
  unfold cranial spinal at *
  grind

theorem uniqueAdjacentSwitch (position : Nat) (boundary : Nat) : cranial «bar-kappara» position boundary ∧ spinal «bar-kappara» (position+1) boundary ↔ boundary=position+1 := by
  unfold cranial spinal at *
  grind

end Talmud.TwoAnatomicalClasses
