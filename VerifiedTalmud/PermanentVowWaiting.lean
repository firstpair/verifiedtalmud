import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 7:1:3. Samuel requires immediate separation for a permanent vow while Rav still allows thirty days.
MODEL: Model elapsed whole days in the waiting period, comparing only permanent and thirty-day vows without acceptance of outside maintenance.
-/
namespace Talmud.PermanentVowWaiting
open Catalog

def test (v : Person) (p : Prop) (d : Nat) := d<30 ∧ (v=«rav» ∨ v=«shmuel-(amora)» ∧ ¬p)

theorem criterion (p : Prop) (d : Nat) :
    test «rav» p d ∧ ¬test «shmuel-(amora)» p d ↔ p ∧ d<30 := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (p : Prop) (d : Nat) (h : test «shmuel-(amora)» p d) :
    test «rav» p d ∧ (¬test «shmuel-(amora)» p (d+1) ↔ d=29) := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

end Talmud.PermanentVowWaiting
