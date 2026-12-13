import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 72b:3-5. Rav Sheshet explains the additional Sabbath wording as extending rescue in the protected case.
MODEL: Compare protected weekday and Sabbath cases with an actual need for rescue. The former tally before this extension is the weekday count only.
-/
namespace Talmud.SabbathRescueExtension
open Catalog

def test (v : Person) (weekday sabbath old extended : Nat) := v=«rav-sheshet» ∧ old=weekday ∧ extended=weekday+sabbath

theorem criterion (w s a b : Nat) (h : test «rav-sheshet» w s a b) :
    b-a=s ∧ (b>2*a ↔ s>w) := by
  simp [test] at * <;> grind

theorem boundary (w s a b k : Nat) (h : test «rav-sheshet» w s a b) :
    test «rav-sheshet» (w-k) (s+k) (a-k) b ↔ k≤w := by
  simp [test] at * <;> grind

end Talmud.SabbathRescueExtension
