import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 51a:18-19. Rabbi Yitzḥak distinguishes tied pouches from tied oxen because the latter can separate.
MODEL: Take a claim to both, an admission of one, and model the evidentiary lower bound after possible separation. Leave the bare speaker unlinked.
-/
namespace Talmud.FinderPouchOath
open Catalog

def objection (lost separable admitted : Nat) := admitted>0 ∧ admitted<lost-separable

theorem criterion (l s a : Nat) (h : a>0) :
    objection l s a ↔ a+s<l := by
  simp [objection] at * <;> omega

theorem boundary (s : Nat) :
    objection 2 s 1 ↔ s=0 := by
  simp [objection] at * <;> omega

/-- Gittin 51a:14-15. Rabbi Natan tests whether the improvement precedes the second purchase. -/
def lien (v : Person) (work sale : Nat) := v=«rabbi-natan-habavli» ∧ work<sale

theorem priorityShift (w s k : Nat) :
    ¬lien «rabbi-natan-habavli» (w+k) s ↔ s-w≤k := by
  simp [lien] at * <;> omega

end Talmud.FinderPouchOath
