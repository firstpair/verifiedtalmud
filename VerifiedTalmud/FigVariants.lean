import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 9b:1-2. Two versions of Rabbi Natan’s report disagree about the fig declaration.
MODEL: Score neither obligation as zero, a vow alone as one, and both as two. No implication for other vows.
-/
namespace Talmud.FigVariants
open Catalog

def test (v : Person) (shammai earlier : Nat) := if v=«rabbi-natan-habavli» then shammai+earlier else 0

theorem invariant (e : Nat) (h : e≤1) :
    test «rabbi-natan-habavli» 1 e=test «rabbi-natan-habavli» 0 e+1 ∧ test «rabbi-natan-habavli» 1 e≤2 := by
  simp [test] at * <;> omega

theorem ambiguous (s e : Nat) (h : s≤1) (_k : e≤1) :
    test «rabbi-natan-habavli» s e=1 ↔ (s=0 ∧ e=1) ∨ (s=1 ∧ e=0) := by
  simp [test] at * <;> omega

end Talmud.FigVariants
