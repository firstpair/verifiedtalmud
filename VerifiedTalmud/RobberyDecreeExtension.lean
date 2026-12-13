import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 4:3:3. Rabban Gamliel responds to the officials by extending the robbery prohibition to non-Jewish victims.
MODEL: Compare the reported distinction with the decree in this narrative only, without extending the change to other rulings or inferring practice elsewhere.
-/
namespace Talmud.RobberyDecreeExtension
open Catalog

def test (v : Person) (d j : Prop) := v=«rabban-gamliel» ∧ (j ∨ d)

theorem criterion (d j : Prop) :
    test «rabban-gamliel» d j ∧ test «rabban-gamliel» d (¬j) ↔ d := by
  simp [test] at * <;> grind

theorem boundary (j k : Prop) :
    (test «rabban-gamliel» True j ↔ test «rabban-gamliel» True k) ∧ ¬(test «rabban-gamliel» False j ↔ test «rabban-gamliel» False k) ↔ (j ↔ ¬k) := by
  simp [test] at * <;> grind

end Talmud.RobberyDecreeExtension
