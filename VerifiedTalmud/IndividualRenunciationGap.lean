import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 67a:2-3. Rava identifies the proposed remedy as relying on Rabbi Eliezer’s rejection of individual renunciation to all.
MODEL: Assume a valid collective renunciation with n relevant recipients, of whom k were individually addressed. Compare just the additional individual requirement.
-/
namespace Talmud.IndividualRenunciationGap
open Catalog

def test (v : Person) (n k : Nat) := k≤n ∧ (v=«rava» ∧ k=n ∨ v=«rabbi-eliezer-b-hyrcanus»)

theorem criterion (n k : Nat) :
    test «rabbi-eliezer-b-hyrcanus» n k ∧ ¬test «rava» n k ↔ k<n := by
  simp [test,«rava»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (n k x : Nat) (q : test «rabbi-eliezer-b-hyrcanus» n k) :
    test «rava» n (k+x) ↔ x=n-k := by
  simp [test,«rava»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.IndividualRenunciationGap
