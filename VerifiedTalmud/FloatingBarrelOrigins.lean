import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 24a:9-11. Rav and Shmuel differ over whether a floating barrel could have survived the journey from Dekira.
MODEL: Use one majority criterion on competing candidate pools. In this illustration only Shmuel admits the upstream cases and all of them are adverse. Ties fail to establish a strict majority, not a ruling.
-/
namespace Talmud.FloatingBarrelOrigins
open Catalog

def test (v : Person) (l m u : Nat) := v=«rav» ∧ l>m ∨ v=«shmuel-(amora)» ∧ l>m+u

theorem criterion (l m u : Nat) :
    test «rav» l m u ∧ ¬test «shmuel-(amora)» l m u ↔ 0<l-m ∧ l-m≤u := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (l m u : Nat) (h : test «rav» l m u) :
    test «shmuel-(amora)» (l+u) m u ∧ ¬test «shmuel-(amora)» m l u := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FloatingBarrelOrigins
