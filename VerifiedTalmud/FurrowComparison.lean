import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 2:1:9. Rav and Yohanan on separation by another crop. The passage distinguishes field contexts.
MODEL: Compare positive strips in whole preliminary furrows. Keep the average field separate from the fifty by two plot.
-/
namespace Talmud.FurrowComparison
open Catalog

def divides (v : Person) (n : Nat) :=
  (if v = «rav» then 1 else 3) ≤ n

theorem mismatch (n : Nat) :
    (divides «rav» n ∧ ¬ divides «rabbi-yochanan-b-napacha» n) ↔ n=1 ∨ n=2 := by
  simp [divides, «rav», «rabbi-yochanan-b-napacha»]
  omega

theorem extension (n k : Nat) (h : divides «rav» n) :
    (divides «rabbi-yochanan-b-napacha» (n+k) ↔ 3-n ≤ k) ∧ 3-n ≤ 2 := by
  simp [divides, «rav», «rabbi-yochanan-b-napacha»] at *
  omega

end Talmud.FurrowComparison
