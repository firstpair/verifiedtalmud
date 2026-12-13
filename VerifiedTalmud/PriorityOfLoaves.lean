import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 83b:19. Rabbi Natan and Rabbi Akiva allow old grain and interpret new as priority relative to other meal offerings.
MODEL: Model the priority test separately from the material’s age. Use strict sequence positions.
-/
namespace Talmud.PriorityOfLoaves
open Catalog

def test (v : Person) (loaves other : Nat) := (v=«rabbi-natan-habavli» ∨ v=«rabbi-akiva») ∧ loaves<other

theorem all (l a b : Nat) :
    test «rabbi-natan-habavli» l (min a b) ↔ test «rabbi-natan-habavli» l a ∧ test «rabbi-akiva» l b := by
  simp [test,«rabbi-natan-habavli»,«rabbi-akiva»] at * <;> omega

theorem shift (l a b k : Nat) (h : test «rabbi-natan-habavli» l a) (p : test «rabbi-akiva» l b) :
    test «rabbi-natan-habavli» (l+k) (min a b) ↔ k<min a b-l := by
  simp [test,«rabbi-natan-habavli»,«rabbi-akiva»] at * <;> omega

end Talmud.PriorityOfLoaves
