import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 125a:10-11. Shmuel confines the disagreement to the first firing. Ulla extends the Sages’ position to that firing even in suspension.
MODEL: For the suspended case compare agreed coverage with coverage under the Sages, numbering firings from one.
-/
namespace Talmud.SuspendedOvenFiring
open Catalog

def test (v : Person) (n : Nat) := v=«shmuel-(amora)» ∧ 2≤n ∨ v=«ulla» ∧ 1≤n

theorem criterion (n : Nat) :
    test «ulla» n ∧ ¬test «shmuel-(amora)» n ↔ n=1 := by
  simp [test,«shmuel-(amora)»,«ulla»] at * <;> grind

theorem boundary (n : Nat) :
    test «ulla» n ↔ test «shmuel-(amora)» (n+1) := by
  simp [test,«shmuel-(amora)»,«ulla»] at * <;> grind

end Talmud.SuspendedOvenFiring
