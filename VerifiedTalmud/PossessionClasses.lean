import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 67a:7-9. Rav Naḥman separates pond and sand field. Shmuel links ten fields with a common use.
MODEL: Model the first version only. Count nonempty use classes, assuming one qualifying act for each class suffices.
-/
namespace Talmud.PossessionClasses
open Catalog

def test (v : Person) (acts : Nat) := (if v=«rav-nachman-b-yaakov» then 2 else 1)≤acts

theorem gap (k : Nat) :
    (test «shmuel-(amora)» k ∧ ¬test «rav-nachman-b-yaakov» k) ↔ k=1 := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> omega

theorem overhead (k : Nat) (h : test «shmuel-(amora)» k) :
    test «rav-nachman-b-yaakov» (k+1) ∧ (¬test «rav-nachman-b-yaakov» k ↔ ¬test «shmuel-(amora)» (k-1)) := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> omega

end Talmud.PossessionClasses
