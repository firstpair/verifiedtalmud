import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 8:6:8. Rav and Rabbi Yohanan disagree about checking for clothing but are not assigned individual sides.
MODEL: Count requests reviewed under the two positions. Exclude necessities and distinguish relief from later discussion of contributors.
-/
namespace Talmud.ClothingReviewDisagreement
open Catalog

def test (v w : Person) (c l n : Nat) := v=«rav» ∧ w=«rabbi-yochanan-b-napacha» ∧ (n≤c+l ∧ (n=0 ∨ n=c))

theorem criterion (c l n m : Nat) (h : test «rav» «rabbi-yochanan-b-napacha» c l n) (q : test «rav» «rabbi-yochanan-b-napacha» c l m) (k : n<m) :
    n=0 ∧ m=c ∧ c+l-m=l := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c l : Nat) :
    (∃ n, test «rav» «rabbi-yochanan-b-napacha» c l n ∧ 0<n) ↔ 0<c := by
  constructor
  · rintro ⟨n,h,k⟩
    unfold test at h
    omega
  · intro h
    exact ⟨c,by simp [test] <;> omega⟩

end Talmud.ClothingReviewDisagreement
