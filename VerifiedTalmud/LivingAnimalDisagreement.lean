import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:3:7. Rabbi Nathan exempts living animals in contrast with the general liability of the opposing account.
MODEL: Count separate otherwise qualifying cases, not the number of animals in one act. Compare liable counts.
-/
namespace Talmud.LivingAnimalDisagreement
open Catalog

def test (v : Person) (p : Prop) (l d n : Nat) := v=«rabbi-natan-habavli» ∧ ((p → n=d) ∧ (¬p → n=l+d))

theorem criterion (l d x y : Nat) (h : test «rabbi-natan-habavli» True l d x) (q : test «rabbi-natan-habavli» False l d y) :
    y-x=l ∧ (x=y ↔ l=0) := by
  simp [test] at * <;> grind

theorem boundary (l d x y : Nat) (h : test «rabbi-natan-habavli» True l d x) (q : test «rabbi-natan-habavli» False l d y) :
    y>2*x ↔ d<l := by
  simp [test] at * <;> grind

end Talmud.LivingAnimalDisagreement
