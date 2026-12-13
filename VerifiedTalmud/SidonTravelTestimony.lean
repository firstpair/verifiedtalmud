import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 122a:3. Abba Yudan reports acceptance of a companion’s account of death and burial.
MODEL: Test the chronology implicit in the report only. Assume strict order of death, burial and the report. No claim of necessity of burial evidence.
-/
namespace Talmud.SidonTravelTestimony
open Catalog

def test (v : Person) (death burial report : Nat) := v=«abba-yudan» ∧ death<burial ∧ burial<report

theorem criterion (d r : Nat) :
    (∃ b, test «abba-yudan» d b r) ↔ d+2≤r := by
  constructor
  · rintro ⟨b,_,x,y⟩
    omega
  · intro h
    exact ⟨d+1,rfl,by omega⟩

theorem boundary (d b r : Nat) (h : test «abba-yudan» d b r) :
    (∀ t, test «abba-yudan» d t r → t=b) ↔ r=d+2 := by
  constructor
  · intro x
    simp [test] at h
    have y := x (d+1) ⟨rfl,by omega⟩
    have z := x (r-1) ⟨rfl,by omega⟩
    omega
  · intro k t u
    simp [test] at * <;> omega

end Talmud.SidonTravelTestimony
