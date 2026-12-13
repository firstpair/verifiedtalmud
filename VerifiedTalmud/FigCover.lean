import VerifiedTalmud.Catalog
/-! Jerusalem Moed Katan 2:5:1–2. SOURCE: the report from
Caesarea distinguishes cutting more straw from thickening the cover.
MODEL: available and required amounts are natural numbers, and a
complete cover means the required amount is reached. -/
namespace Talmud.FigCover
open Catalog

def possible (p : Person) (stock field need : Nat) :=
  (p=«rabbi-yehudah-b-ilai» ∧ need≤stock) ∨ (p=«rabbi-yose-b-chalafta» ∧ need≤stock+field)

theorem gap (a b n : Nat) :
    (possible «rabbi-yose-b-chalafta» a b n ∧ ¬ possible «rabbi-yehudah-b-ilai» a b n) ↔ a<n ∧ n≤a+b := by
  simp +decide [possible,and_comm]

theorem shortfall (a b n : Nat) :
    possible «rabbi-yose-b-chalafta» a b n ↔ n-a≤b := by
  simp +decide [possible]
  omega

theorem none (a n : Nat) :
    possible «rabbi-yose-b-chalafta» a 0 n ↔ possible «rabbi-yehudah-b-ilai» a 0 n := by
  simp +decide [possible]

theorem smallest (a n : Nat) (lt : a<n) :
    possible «rabbi-yose-b-chalafta» a (n-a) n ∧ ¬ possible «rabbi-yose-b-chalafta» a (n-a-1) n ∧ ¬ possible «rabbi-yehudah-b-ilai» a (n-a) n := by
  simp +decide [possible]
  omega

theorem reallocate (a b k n : Nat) (h : k≤b) :
    (possible «rabbi-yose-b-chalafta» (a+k) (b-k) n ↔ possible «rabbi-yose-b-chalafta» a b n) ∧
    ((possible «rabbi-yehudah-b-ilai» (a+k) (b-k) n ∧ ¬ possible «rabbi-yehudah-b-ilai» a b n) ↔ a<n ∧ n≤a+k) := by
  simp +decide [possible]
  omega

end Talmud.FigCover
