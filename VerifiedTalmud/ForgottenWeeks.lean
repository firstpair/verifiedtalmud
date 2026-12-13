import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 68a:8. Rav and Shmuel’s initial reading distinguishes lifelong ignorance from prior awareness followed by forgetting.
MODEL: Compare positive numbers of affected Sabbaths with one aggregate obligation in the initial reading only.
-/
namespace Talmud.ForgottenWeeks
open Catalog

def test (v : Person) (prior : Prop) (weeks total : Nat) := (v=«rav» ∨ v=«shmuel-(amora)») ∧ 0<weeks ∧ ((prior ∧ total=weeks) ∨ (¬prior ∧ total=1))

theorem diagnose (w t : Nat) :
    (test «rav» True w t ∧ test «shmuel-(amora)» False w t) ↔ w=1 ∧ t=1 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem combine (a b x y : Nat) (h : test «rav» True a x) (k : test «shmuel-(amora)» True b y) :
    test «rav» True (a+b) (x+y) ∧ ¬test «shmuel-(amora)» False (a+b) (x+y) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ForgottenWeeks
