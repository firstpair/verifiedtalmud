import VerifiedTalmud.Catalog
/-! 43b:1. Model Rav Pappa’s paired obligations on successive days. Each pair starts at a natural-number day index. -/
namespace Talmud.AlternatingBailments
open Catalog

def shifts (p : Person) (day : Nat) : List Nat := if p = «rav-pappa» then [day,day+1] else []


theorem overlap (a b : Nat) :
    (∃ n, n ∈ shifts «rav-pappa» a ∧ n ∈ shifts «rav-pappa» b) ↔ a ≤ b + 1 ∧ b ≤ a + 1 := by simp [shifts]; omega

theorem successor (d : Nat) :
    ∀ n, n ∈ shifts «rav-pappa» d ∧ n ∈ shifts «rav-pappa» (d+1) ↔ n = d+1 := by intro n; simp [shifts]; omega

end Talmud.AlternatingBailments
