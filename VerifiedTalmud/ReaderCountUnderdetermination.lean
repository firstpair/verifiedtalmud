import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 23a:6. The discussion explains the later Yom Kippur departure either by an additional reader or a longer prayer order.
MODEL: Use a common baseline with one positive increment. Assign reader time to the Rabbi Akiva explanation and service time to the Rabbi Yishmael explanation, without actual durations.
-/
namespace Talmud.ReaderCountUnderdetermination
open Catalog

def test (v : Person) (b r s t : Nat) := v=«rabbi-akiva» ∧ 0<r ∧ t=b+r ∨ v=«rabbi-yishmael-b-elisha» ∧ 0<s ∧ t=b+s

theorem criterion (b r s t : Nat) (h : test «rabbi-akiva» b r s t) :
    test «rabbi-yishmael-b-elisha» b r s t ↔ r=s := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (b t : Nat) :
    (∃ d, test «rabbi-akiva» b d d t ∧ test «rabbi-yishmael-b-elisha» b d d t) ↔ b<t := by
  constructor
  · rintro ⟨d,h,_⟩
    simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at h
    omega
  · intro h
    exact ⟨t-b,by simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] <;> omega⟩

end Talmud.ReaderCountUnderdetermination
