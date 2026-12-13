import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 20a:9-14. Abaye initially defends the favorable reading of the two redemption valuations.
MODEL: Compare assessment bases before proration. The stringent reading is the proposed alternative.
-/
namespace Talmud.RedemptionSpread
open Catalog

def test (v : Person) (a b : Nat) := if v=«abaye» then min a b else max a b

theorem inversion (a b k : Nat) :
    test «abaye» a b ≤ k ∧ k < max a b ↔ (a≤k ∧ k<b) ∨ (b≤k ∧ k<a) := by
  simp [test] at * <;> omega

theorem paired (a b : Nat) :
    test «abaye» a b+max a b=a+b ∧ (2*test «abaye» a b=a+b ↔ a=b) := by
  simp [test] at * <;> omega

end Talmud.RedemptionSpread
