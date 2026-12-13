import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 1:3:1. Judah reports Ben Kukhri's statement about payment, while Yohanan ben Zakkai speaks about nonpayment. Priests are not made to give pledges.
MODEL: Distinguish the logical content of the two conditionals from broader reconstructions of the disagreement. A pledge is a separate enforcement mechanism.
-/
namespace Talmud.PriestPledges
open Catalog

def statement (v : Person) (paid fault : Prop) :=
  if v = «rabbi-yehudah-b-ilai» then paid → ¬ fault else ¬ paid → fault

theorem simultaneous (p f : Prop) :
    statement «rabbi-yehudah-b-ilai» p f ∧ statement «rabban-yochanan-b-zakkai» p f
    ↔ (f ↔ ¬ p) := by
  simp [statement, «rabbi-yehudah-b-ilai», «rabban-yochanan-b-zakkai»]
  grind

theorem distinct :
    (∃ p f, statement «rabbi-yehudah-b-ilai» p f ∧ ¬ statement «rabban-yochanan-b-zakkai» p f) ∧
    (∃ p f, statement «rabban-yochanan-b-zakkai» p f ∧ ¬ statement «rabbi-yehudah-b-ilai» p f) := by
  constructor
  · exact ⟨False,False,by simp [statement, «rabbi-yehudah-b-ilai», «rabban-yochanan-b-zakkai»]⟩
  · exact ⟨True,True,by simp [statement, «rabbi-yehudah-b-ilai», «rabban-yochanan-b-zakkai»]⟩

theorem notEnforced (f : Prop) (h : statement «rabban-yochanan-b-zakkai» False f) :
    ¬ (f → False) := by
  simp [statement, «rabbi-yehudah-b-ilai», «rabban-yochanan-b-zakkai»] at h
  exact fun n => n h

end Talmud.PriestPledges
