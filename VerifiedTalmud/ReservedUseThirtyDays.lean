import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:1:7. Abbahu reports Yoḥanan on a delayed dedication retaining use for thirty days but blocking alienation.
MODEL: Restrict to the opening animal example. Count elapsed days from zero and track reserved use only, excluding the later corrected monetary case.
-/
namespace Talmud.ReservedUseThirtyDays
open Catalog

def test (v : Person) (origin day : Nat) := v=«rabbi-yochanan-b-napacha» ∧ origin≤day ∧ day<origin+30

theorem criterion (o d k : Nat) (_h : test «rabbi-yochanan-b-napacha» o d) :
    ¬test «rabbi-yochanan-b-napacha» o (d+k) ↔ 30-(d-o)≤k := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (_h : a≤b) :
    (∃ d, test «rabbi-yochanan-b-napacha» a d ∧ test «rabbi-yochanan-b-napacha» b d) ↔ b-a<30 := by
  constructor
  · rintro ⟨d,h,k⟩
    simp [test] at * <;> omega
  · intro h
    exact ⟨b,by simp [test] <;> omega,by simp [test]⟩

end Talmud.ReservedUseThirtyDays
