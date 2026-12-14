import VerifiedTalmud.Catalog

namespace Talmud.AgeSixBoundary
open Catalog

/- SOURCE: Ketubot 65b:8–9.
MODELING: Use whole years. Compare inclusive and exclusive readings of until six in light of the example from Rav Asi concerning the mother's eruv. -/

def inclusive (age : Nat) := age≤6

def exclusive (age : Nat) := age<6

def witness (p : Person) (age : Nat) := p=«rav-assi» ∧ age=6

theorem onlyDisputedAge (age : Nat) : inclusive age ∧ ¬exclusive age ↔ witness «rav-assi» age := by
  unfold inclusive exclusive witness at *
  grind

theorem effectOnTheFollowingYear (age : Nat) : witness «rav-assi» age → inclusive (age-1) ∧ exclusive (age-1) ∧ ¬inclusive (age+1) ∧ ¬exclusive (age+1) := by
  unfold inclusive exclusive witness at *
  grind

end Talmud.AgeSixBoundary
