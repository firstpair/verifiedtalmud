import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:4:14. Rabbi Hoshaia distinguishes the two successive gifts, although each contains food and wine.
MODEL: Test a hypothetical threshold explanation of the two descriptions. Use an ordered index of gift size without imposing a legal minimum or exclusivity on the obligations.
-/
namespace Talmud.PurimGiftEvidence
open Catalog

def test (v : Person) (first second threshold : Nat) := v=«rabbi-oshaya» ∧ first<threshold ∧ threshold≤second

theorem criterion (f s : Nat) :
    (∃ t, test «rabbi-oshaya» f s t) ↔ f<s := by
  constructor
  · rintro ⟨t,k⟩
    simp [test] at k <;> omega
  · intro k
    exact ⟨s,by simp [test,k]⟩

theorem boundary (f s t : Nat) (h : test «rabbi-oshaya» f s t) :
    (∀ u, test «rabbi-oshaya» f s u → u=t) ↔ s=f+1 := by
  constructor
  · intro k
    have x := k s (by simp [test] at * <;> omega)
    have y := k (f+1) (by simp [test] at * <;> omega)
    omega
  · intro k u p
    simp [test] at * <;> omega

end Talmud.PurimGiftEvidence
