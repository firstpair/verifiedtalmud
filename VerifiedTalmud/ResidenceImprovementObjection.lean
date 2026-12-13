import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 110b:1-2. Rabban Shimon ben Gamliel objects even to compulsory improvement of residence.
MODEL: For unequal quality moves within the stated territorial scope test compulsion under the first view versus his objection. Hold unrelated obstacles absent and retain the ban on switching settlement type.
-/
namespace Talmud.ResidenceImprovementObjection
open Catalog

def test (v : Person) (u s : Prop) (x y : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (s ∧ x<y ∧ ¬u)

theorem criterion (s : Prop) (x y : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» False s x y ∧ ¬test «rabban-shimon-b-gamliel-(ii)» True s x y ↔ s ∧ x<y := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (x y k : Nat) (q : y≤x) :
    test «rabban-shimon-b-gamliel-(ii)» False s x (y+k) ↔ s ∧ x-y<k := by
  simp [test] at * <;> grind

end Talmud.ResidenceImprovementObjection
