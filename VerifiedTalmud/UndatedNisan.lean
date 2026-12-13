import VerifiedTalmud.Catalog

namespace Talmud.UndatedNisan
open Catalog

/- SOURCE: Ketubot 94b:11–12.
MODELING: Compare an exact day with a possible interval for a month-only deed in Rav Yosef's case. His twenty-ninth is a possible counterexample to priority, not a finding of the actual date or the month's last day. -/

def laterPossible (lower : Nat) (upper : Nat) (fixedDay : Nat) := ∃ day : Nat, lower≤day ∧ day≤upper ∧ fixedDay<day

def uncertainty (p : Person) (lower : Nat) (upper : Nat) (fixedDay : Nat) := p=«rav-yosef-b-chiyya» ∧ fixedDay=5 ∧ lower=1 ∧ 29≤upper

theorem testOfAdversePossibility (lower : Nat) (upper : Nat) (fixedDay : Nat) : lower≤upper → (laterPossible lower upper fixedDay ↔ fixedDay<upper) := by
  unfold laterPossible
  intro h
  constructor
  · grind
  · intro a
    exact ⟨upper,h,Nat.le_refl _,a⟩

theorem priorityIsNotChronology (lower : Nat) (upper : Nat) (fixedDay : Nat) : uncertainty «rav-yosef-b-chiyya» lower upper fixedDay → laterPossible lower upper fixedDay ∧ ∃ day : Nat, lower≤day ∧ day≤upper ∧ day<fixedDay := by
  unfold uncertainty laterPossible
  intro h
  exact ⟨⟨29,by grind,by grind,by grind⟩,1,by grind,by grind,by grind⟩

end Talmud.UndatedNisan
