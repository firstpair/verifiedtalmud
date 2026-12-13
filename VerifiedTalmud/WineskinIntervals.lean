import VerifiedTalmud.Catalog
/-! 33a:12. COMPLEMENTARY MEASURES Combine Ammi’s total duration with Rava’s interval for renewal in hours. -/
namespace Talmud.WineskinIntervals
open Catalog

def hours (p : Person) : Nat := if p = «rabbi-ammi» then 3 * 24 else if p = «rava» then 24 else 0

theorem cycles (n : Nat) : n * hours «rava» = hours «rabbi-ammi» ↔ n = 3 := by
  change n*24 = 72 ↔ _; omega

theorem internal (n : Nat) :
    (0 < n * hours «rava» ∧ n * hours «rava» < hours «rabbi-ammi») ↔ n = 1 ∨ n = 2 := by
  change (0 < n*24 ∧ n*24 < 72) ↔ _; omega

end Talmud.WineskinIntervals
