import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:1:2. Rabbi Jacob bar Aha explains the different betrothal standards against the background of the schools’ oath thresholds.
MODEL: Let a stand for one maah and d for a dinar on a common perutah scale with 1<a<d. Compare qualification under both schools for either claim c or betrothal. Flag s selects Shammai’s school.
-/
namespace Talmud.OathSilverThresholds
open Catalog

def test (v : Person) (c s : Prop) (a d x : Nat) := v=«rabbi-yaakov-b-acha» ∧ (1<a ∧ a<d ∧ ((c ∧ ((s ∧ a≤x) ∨ (¬s ∧ 2*a≤x))) ∨ (¬c ∧ ((s ∧ d≤x) ∨ (¬s ∧ 1≤x)))))

theorem criterion (a d : Nat) (p : 1<a) (q : a<d) :
    test «rabbi-yaakov-b-acha» True True a d a ∧ ¬test «rabbi-yaakov-b-acha» True False a d a ∧ ¬test «rabbi-yaakov-b-acha» False True a d a ∧ test «rabbi-yaakov-b-acha» False False a d a := by
  simp [test] at * <;> grind

theorem boundary (a d x : Nat) (q : test «rabbi-yaakov-b-acha» True False a d x) (h : test «rabbi-yaakov-b-acha» False True a d x) :
    test «rabbi-yaakov-b-acha» True True a d x ∧ test «rabbi-yaakov-b-acha» False False a d x := by
  simp [test] at * <;> grind

end Talmud.OathSilverThresholds
