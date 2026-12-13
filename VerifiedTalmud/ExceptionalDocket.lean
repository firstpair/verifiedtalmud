import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 6:6:1. The Sages answer Rabbi Eliezer’s appeal to Shimon ben Shetah by noting eighty cases and the ordinary single-day limit.
MODEL: Compare the reported docket to a capacity of one case per day. No procedural extrapolation from the exceptional account.
-/
namespace Talmud.ExceptionalDocket
open Catalog

def test (v w : Person) (d n : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«shimon-b-shetach» ∧ (n≤d)

theorem criterion (d : Nat) (q : test «rabbi-eliezer-b-hyrcanus» «shimon-b-shetach» d 80) :
    79≤d-1 ∧ ¬test «rabbi-eliezer-b-hyrcanus» «shimon-b-shetach» 1 80 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«shimon-b-shetach»] at * <;> grind

theorem boundary (a b : Nat) (q : test «rabbi-eliezer-b-hyrcanus» «shimon-b-shetach» a b) (h : test «rabbi-eliezer-b-hyrcanus» «shimon-b-shetach» (80-a) (80-b)) (k : a≤80) :
    a=b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«shimon-b-shetach»] at * <;> grind

end Talmud.ExceptionalDocket
