import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 27a:2-3. One explanation of Shmuel distinguishes releasing oneself from releasing a co-wife by a superior act.
MODEL: Assume an otherwise effective personal release. Test the extra quality requirement only.
-/
namespace Talmud.ReleaseDirection
open Catalog

def test (v : Person) (self superior : Prop) := v=«shmuel-(amora)» ∧ (self ∨ superior)

theorem split (s : Prop) :
    (test «shmuel-(amora)» True s ∧ ¬test «shmuel-(amora)» False s) ↔ ¬s := by
  simp [test] at * <;> grind

theorem inference (s : Prop) (h : test «shmuel-(amora)» False s) :
    s ∧ test «shmuel-(amora)» True s := by
  simp [test] at * <;> grind

end Talmud.ReleaseDirection
