import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Makkot 2:6:1-2. The three cities Moses designated across the Jordan begin receiving together with the other three after settlement.
MODEL: Test the simultaneous activation rule with valid substitute designations included in the western count. Ignore route geography.
-/
namespace Talmud.JointCityActivation
open Catalog

def test (v : Person) (east west : Nat) (settled : Prop) := v=«moses» ∧ east≤3 ∧ west≤3 ∧ east+west=6 ∧ settled

theorem criterion (e w : Nat) (s : Prop) :
    test «moses» e w s ↔ e=3 ∧ w=3 ∧ s := by
  simp [test] at * <;> grind

theorem boundary (w k : Nat) (h : w≤3) :
    test «moses» 3 (w+k) True ↔ k=3-w := by
  simp [test] at * <;> grind

end Talmud.JointCityActivation
