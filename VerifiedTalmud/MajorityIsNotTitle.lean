import VerifiedTalmud.Catalog

namespace Talmud.MajorityIsNotTitle
open Catalog

/- SOURCE: Bava Kamma 27b:1.
MODELING: Use an unresolved monetary claim resting solely on the more common usage. Represent the rejected shortcut by strict majority and leave the claimant's burden unsatisfied without independent evidence. -/

def popular (supporters : Nat) (others : Nat) := others<supporters

def shortcut (yes no : Nat) (proofGiven : Prop) := proofGiven ∨ no<yes

theorem whichCasesOverreach (supporters : Nat) (others : Nat) : ∀ h : Prop, shortcut supporters others h ∧ ¬h ↔ popular supporters others ∧ ¬h := by
  unfold popular shortcut at *
  grind

theorem arbitrarilyStrongMajority (others : Nat) : ∀ margin : Nat, shortcut (others+margin+1) others False ∧ ¬shortcut others (others+margin+1) False := by
  unfold shortcut at *
  grind

end Talmud.MajorityIsNotTitle
