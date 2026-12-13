import VerifiedTalmud.Catalog
/-! 83a:5–6. CALCULATION The extra thirty days in Rav Naḥman’s report are independent of the rooting estimate. -/
namespace Talmud.GraftLeadTime
open Catalog

def rooting (p : Option Person) : Nat :=
  if p = some «rabbi-yehudah-b-ilai» then 3 else if p = some «rabbi-yose-b-chalafta» ∨ p = some «shimon-bar-yochai» then 2*7 else 30
def lead (p : Option Person) := rooting p + 30

theorem window (n : Nat) :
    (lead (some «rabbi-yehudah-b-ilai») ≤ n ∧ n < lead (some «rabbi-yose-b-chalafta»)) ↔ 33 ≤ n ∧ n ≤ 43 := by
  change (33 ≤ n ∧ n < 44) ↔ _; omega

theorem middle (n : Nat) :
    (lead (some «rabbi-yose-b-chalafta») ≤ n ∧ lead (some «shimon-bar-yochai») ≤ n ∧ n < lead none) ↔
    44 ≤ n ∧ n ≤ 59 := by
  change (44 ≤ n ∧ 44 ≤ n ∧ n < 60) ↔ _; omega

end Talmud.GraftLeadTime
