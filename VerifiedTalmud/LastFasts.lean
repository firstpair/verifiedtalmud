import VerifiedTalmud.Catalog


namespace Talmud.LastFasts
open Catalog
set_option autoImplicit false

/-! Count public fasts separately from calendar days. The two
explanations and the unresolved Thursday question remain distinct. -/
inductive Reason where | mountain | burden
def voice : Reason → Option Person
  | .mountain => some «rebbi-yudan-b-rebbi-hama-of-kefar-tehamin»
  | .burden => none

def comparison : Reason → Option (Person × Nat)
  | .mountain => some («moses»,40)
  | .burden => none

theorem comparison_source (r : Reason) :
    (∃ n, comparison r = some («moses»,n) ∧ 13 < n) ↔
      voice r = some «rebbi-yudan-b-rebbi-hama-of-kefar-tehamin» := by
  cases r <;> simp [comparison,voice]

theorem missing_conversion (n : Nat) (h : n + 7 = 13) :
    ¬ ∃ scale : Nat, 40 = (n+7) * scale := by
  rw [h]
  omega

def extra (i : Nat) := 6 < i ∧ i ≤ 13
theorem index (i : Nat) :
    extra i ↔ ∃ j, 1 ≤ j ∧ j ≤ 7 ∧ i = 6+j := by
  unfold extra
  constructor
  · intro h
    exact ⟨i-6,by omega⟩
  · rintro ⟨j,a,b,c⟩
    omega

inductive Thursday where | one | both
def openings (r : Thursday) (mon thu : Nat) :=
  mon + (match r with | .one => 1 | .both => 2) * thu

theorem gap (m t : Nat) :
    openings .both m t = openings .one m t + t := by
  simp [openings]
  <;> omega

theorem ambiguity (m t : Nat) :
    (∀ r s, openings r m t = openings s m t) ↔ t = 0 := by
  constructor
  · intro h
    have e := h .both .one
    rw [gap] at e
    omega
  · rintro rfl r s
    simp [openings]

end Talmud.LastFasts
