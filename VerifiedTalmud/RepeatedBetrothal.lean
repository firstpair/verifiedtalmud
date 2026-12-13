import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 51a:10. For successive maamar with two women, Rabban Gamliel requires a writ and release for the first only. The Sages require two writs but a single release.
MODEL: Index the first and second women by one and two. Model only the distribution of writs without deciding which woman receives the release.
-/
namespace Talmud.RepeatedBetrothal
open Catalog

def writ (v : Person) (i : Nat) := 1≤i ∧ i≤(if v=«rabban-gamliel» then 1 else 2)
def sufficient (v : Person) (i j : Nat) := writ v i ∧ writ v j ∧ ∀ k, writ v k → k=i ∨ k=j

theorem collapse (i j : Nat) :
    sufficient «rabban-gamliel» i j ↔ i=1 ∧ j=1 := by
  simp [sufficient,writ]; grind

theorem extra (i : Nat) (h : 1≤i) (k : i≤2) :
    ¬writ «rabban-gamliel» i ↔ i=2 := by
  simp [writ] at * <;> omega

end Talmud.RepeatedBetrothal
