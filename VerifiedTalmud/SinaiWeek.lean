import VerifiedTalmud.Catalog

namespace Talmud.SinaiWeek
open Catalog

/- SOURCE: Shabbat 87a:1–3.
MODELING: Count only days with their preceding night under Moses’ interpretation. The starting partial day falls outside the two complete days. No conversion to an absolute calendar. -/

def schedule (reader agent : Person) (partialDay fullDays nextMorning : Nat) :=
  reader = «rabbi-yose-b-chalafta» ∧ agent = «moses» ∧
  fullDays = 2 ∧ nextMorning = partialDay + 1 + fullDays

theorem shift (s d n : Nat) (h : schedule «rabbi-yose-b-chalafta» «moses» s d n) :
    n = (s+1)+2 ∧ n ≠ s+2 := by
  unfold schedule at h
  omega

theorem sharedEnd (s t : Nat) :
    (∃ d, schedule «rabbi-yose-b-chalafta» «moses» s d (t+2)) ↔ t = s+1 := by
  constructor
  · rintro ⟨d,h⟩
    have := shift _ _ _ h
    omega
  · rintro rfl
    exact ⟨2,rfl,rfl,rfl,rfl⟩

theorem sabbath (s : Nat) :
    (∃ d, schedule «rabbi-yose-b-chalafta» «moses» s d 7) ↔ s = 4 := by
  simp [schedule] <;> omega

end Talmud.SinaiWeek
