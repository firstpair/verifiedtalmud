import VerifiedTalmud.Catalog
import VerifiedTalmud.CalendarCore
/-! 11a:1–2 with 10b:10. Compare named calendar accounts on the creation, patriarchal dates, shared personal events, end of compulsory labor and redemptions. A slot marks a month or festival exactly as formulated. -/
namespace Talmud.CalendarPartition
open Catalog

inductive DateLabel | tishri | nisan | newYear | passover deriving DecidableEq
open DateLabel
inductive Occasion | creation | births | deaths | personal (e : CalendarCore.Event × Person)
  | laborEnds | exodus | future
open Occasion
def disputed : Occasion → Bool
  | creation | births | deaths | future => true
  | _ => false
def dateOf (sage : Person) : Occasion → DateLabel
  | personal (.born,_) => passover
  | personal _ | laborEnds => newYear
  | exodus => nisan
  | _ => if sage = «rabbi-eliezer-b-hyrcanus» then tishri else nisan
theorem exhaustive (e : Occasion) :
    dateOf «rabbi-yehoshua-b-hananyah» e ≠ dateOf «rabbi-eliezer-b-hyrcanus» e ↔ disputed e = true := by
  cases e <;> try decide
  case personal u => rcases u with ⟨ev,p⟩; cases ev <;> simp [dateOf,disputed]
theorem fixed (e : CalendarCore.Event × Person) (_h : e ∈ CalendarCore.core) :
    dateOf «rabbi-yehoshua-b-hananyah» (personal e) = dateOf «rabbi-eliezer-b-hyrcanus» (personal e) := by
  rcases e with ⟨ev,p⟩; cases ev <;> rfl
theorem explanation (p : Person) (h : p = «rabbi-eliezer-b-hyrcanus» ∨ p = «rabbi-yehoshua-b-hananyah») :
    dateOf p future = dateOf p exodus ↔ p = «rabbi-yehoshua-b-hananyah» := by
  rcases h with rfl|rfl <;> decide

end Talmud.CalendarPartition
