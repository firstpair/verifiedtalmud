import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 5a:12-13. Rava tests whether the witnesses could travel from Sura to Nehardea in the available time.
MODEL: Evaluate only temporal compatibility under ordinary travel, ignoring exceptional speed. Take times on one ordered day with a nonnegative travel requirement.
-/
namespace Talmud.OrdinaryJourneyWitnesses
open Catalog

def test (v : Person) (m e t : Nat) := v=«rava» ∧ (m≤e ∧ t≤e-m)

theorem criterion (m e t f : Nat) :
    test «rava» m e f ∧ ¬test «rava» m e t ↔ m+f≤e ∧ e<m+t := by
  simp [test] at * <;> grind

theorem boundary (m e t a b : Nat) (h : test «rava» m e t) :
    test «rava» (m+a) e (t+b) ↔ a+b≤e-(m+t) := by
  simp [test] at * <;> grind

end Talmud.OrdinaryJourneyWitnesses
