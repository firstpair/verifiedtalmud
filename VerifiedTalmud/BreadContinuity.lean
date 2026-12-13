import VerifiedTalmud.Catalog

namespace Talmud.BreadContinuity
open Catalog
set_option autoImplicit false

/-! DISPUTE the removal and replacement interval. MODEL the old
bread present until removal and the new present after replacement.
The evening endpoint is the last acceptable slot before overnight. -/
def continuous (opinion : Option Person) (remove place evening : Nat) :=
  place ≤ remove ∨ (opinion = some «rabbi-yose-b-chalafta» ∧ place ≤ evening)

theorem difference (r p e : Nat) :
    (continuous (some «rabbi-yose-b-chalafta») r p e ∧ ¬continuous none r p e) ↔
      r < p ∧ p ≤ e := by
  simp [continuous]
  omega

theorem exact_slack (r d e : Nat) (h : r ≤ e) :
    continuous (some «rabbi-yose-b-chalafta») r (r+d) e ↔ d ≤ e-r := by
  simp [continuous]
  omega

theorem duration_inconclusive (day duration : Nat) (h : 0 < duration) (k : duration ≤ day) :
    continuous (some «rabbi-yose-b-chalafta») 0 duration day ∧
    ¬continuous (some «rabbi-yose-b-chalafta») day (day+duration) day := by
  simp [continuous,k]
  <;> omega

def studyExample (speaker : Person) (morning evening : Nat) :=
  speaker = «rabbi-ammi» ∧ 1 ≤ morning ∧ 1 ≤ evening

theorem distribution (n : Nat) :
    (∃ a b, a+b = n ∧ studyExample «rabbi-ammi» a b) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨a,b,k,_,h,l⟩
    omega
  · intro h
    exact ⟨1,n-1,by omega,rfl,by omega,by omega⟩

theorem total_alone (n : Nat) (h : 2 ≤ n) :
    (∃ a b, a+b = n ∧ studyExample «rabbi-ammi» a b) ∧
      ¬studyExample «rabbi-ammi» n 0 :=
  ⟨(distribution _).mpr h, by simp [studyExample]⟩

end Talmud.BreadContinuity
