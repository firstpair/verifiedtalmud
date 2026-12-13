import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 1:2:6.
MODEL: The distance condition alone, in integral mil. Apply it to the
reported student, without claiming any measured distance for the towns.
Keep the earlier prediction distinct from this geographical test.
-/

namespace Talmud.TeacherDistance
open Catalog

def passes (student : Person) (d : Nat) :=
  student = «rebbi-tanhum-b-jeremiah» ∧ 12 ≤ d

theorem shortfall (d k : Nat) :
    passes «rebbi-tanhum-b-jeremiah» (d+k) ↔ 12-d ≤ k := by
  simp [passes]
  omega

theorem conflictingEstimates (lo hi : Nat) :
    (∃ d e, lo ≤ d ∧ d ≤ hi ∧ lo ≤ e ∧ e ≤ hi ∧
      ¬ passes «rebbi-tanhum-b-jeremiah» d ∧ passes «rebbi-tanhum-b-jeremiah» e) ↔
    lo < 12 ∧ 12 ≤ hi := by
  constructor
  · rintro ⟨d,e,_,_,_,_,x,y⟩
    simp [passes] at x y
    omega
  · intro h
    exact ⟨11,12,by omega,by omega,by omega,by omega,by simp [passes],by simp [passes]⟩

theorem inferredBound (a b : Nat)
    (h : ¬ passes «rebbi-tanhum-b-jeremiah» a)
    (k : passes «rebbi-tanhum-b-jeremiah» (a+b)) :
    a ≤ 11 ∧ 0 < b ∧ 12-a ≤ b := by
  simp [passes] at h k
  omega

def prediction (speaker hearer : Person) (day endWeek : Nat) :=
  speaker = «rabbi-eliezer-b-hyrcanus» ∧ hearer = «ema-shalom» ∧ day < endWeek

theorem traditionWeaker (endWeek : Nat) :
    ∃ day, 0 < day ∧ ¬ prediction «rabbi-eliezer-b-hyrcanus» «ema-shalom» day endWeek := by
  exact ⟨endWeek+1,by omega,by simp [prediction]⟩

end Talmud.TeacherDistance
