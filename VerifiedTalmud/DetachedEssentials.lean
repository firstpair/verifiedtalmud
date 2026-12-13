import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 21b:10-13. Shmuel explains the first ruling by reserving the essential text. Rabbi Yehuda requires detached writing and signing.
MODEL: Compare after-the-fact cases where signatures occur after detachment and all other conditions hold.
-/
namespace Talmud.DetachedEssentials
open Catalog

def test (v : Person) (form essentials : Prop) := essentials ∧ (v=«shmuel-(amora)» ∨ form)

theorem boundary (f e : Prop) :
    (test «shmuel-(amora)» f e ∧ ¬test «rabbi-yehudah-b-ilai» f e) ↔ ¬f ∧ e := by
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem failure (f e : Prop) (h : ¬test «shmuel-(amora)» f e) :
    ¬test «rabbi-yehudah-b-ilai» f e ∧ ¬test «shmuel-(amora)» True e := by
  simp [test,«shmuel-(amora)»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.DetachedEssentials
