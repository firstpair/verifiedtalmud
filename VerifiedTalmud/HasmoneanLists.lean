import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 82a:7-8. Rav Dimi and Ravin share the first three categories of the reported decree and differ over the fourth.
MODEL: Code the three shared categories by indices zero through two and the alternate fourth labels by three and four.
-/
namespace Talmud.HasmoneanLists
open Catalog

def test (v : Person) (label : Nat) := label<3 ∨ label=(if v=«rav-dimi» then 3 else 4)

theorem overlap (n : Nat) :
    (test «rav-dimi» n ∧ test «ravin» n) ↔ n<3 := by
  simp [test,«rav-dimi»,«ravin»] at * <;> omega

theorem separate (n : Nat) :
    ¬(test «rav-dimi» n ↔ test «ravin» n) ↔ n=3 ∨ n=4 := by
  simp [test,«rav-dimi»,«ravin»] at * <;> omega

end Talmud.HasmoneanLists
