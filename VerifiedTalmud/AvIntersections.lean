import VerifiedTalmud.Catalog
/-! 30a:2–5. COMBINATION Days of Av numbered from one. The weekday offset is the number of days before the ninth in its week. -/
namespace Talmud.AvIntersections
open Catalog

def inPeriod (s : Person) (offset day : Nat) :=
  (s = «rabbi-meir» ∧ day ≤ 9) ∨ (s = «rabban-shimon-b-gamliel-(ii)» ∧ 9 ≤ day + offset ∧ day + offset < 16) ∨
  (s = «rava» ∧ 9 ≤ day + offset ∧ day ≤ 9)

theorem intersection (k d : Nat) (hk : k ≤ 6) :
    inPeriod «rava» k d ↔ inPeriod «rabbi-meir» k d ∧ inPeriod «rabban-shimon-b-gamliel-(ii)» k d := by
  have a : «rava» ≠ «rabbi-meir» := by decide
  have b : «rava» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  have c : «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  simp [inPeriod,a,b,c, Ne.symm a, Ne.symm b,Ne.symm c]
  omega

theorem endpoint (k n : Nat) (h : k ≤ 6) : inPeriod «rava» k n ↔ 9 - k ≤ n ∧ n ≤ 9 := by
  rw [intersection k n h]
  have a : «rabbi-meir» ≠ «rava» := by decide
  have b : «rabban-shimon-b-gamliel-(ii)» ≠ «rava» := by decide
  have c : «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  simp [inPeriod,a,b,c,Ne.symm c]
  omega

def restricted (s : Person) (hour : Nat) (last : Bool) := s = «rav-yehudah-b-yechezkel» ∧ hour ≥ 6 ∧ last = true

theorem bothNecessary :
    (∃ t, t ≥ 6 ∧ ¬ restricted «rav-yehudah-b-yechezkel» t false) ∧
    (∃ t, t < 6 ∧ ¬ restricted «rav-yehudah-b-yechezkel» t true) ∧ restricted «rav-yehudah-b-yechezkel» 6 true := by
  exact ⟨⟨6,by simp [restricted]⟩,⟨5,by simp [restricted]⟩,by simp [restricted]⟩

end Talmud.AvIntersections
