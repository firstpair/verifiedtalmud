import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 18a:9-11. Rav requires partial collection together with converting the balance into debt, while Samuel accepts either.
MODEL: Compare the two events by their times, assuming both eventually occur. Track whether the obligation has entered the class subject to remission by the chosen time.
-/
namespace Talmud.KetubahDebtTrigger
open Catalog

def test (v : Person) (p d t : Nat) := v=«rav» ∧ p≤t ∧ d≤t ∨ v=«shmuel-(amora)» ∧ (p≤t ∨ d≤t)

theorem criterion (p d t : Nat) :
    test «shmuel-(amora)» p d t ∧ ¬test «rav» p d t ↔ min p d≤t ∧ t<max p d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p d t : Nat) (q : test «shmuel-(amora)» p d t) :
    test «rav» p d t ↔ max p d-min p d≤t-min p d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.KetubahDebtTrigger
