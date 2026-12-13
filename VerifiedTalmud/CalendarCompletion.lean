import VerifiedTalmud.Catalog

namespace Talmud.CalendarCompletion
open Catalog

/- SOURCE: Rosh Hashanah 4b:11–12.
MODELING: Use Eleazar’s report of Oshaya on seven days including the festival itself. Compare the proposed eight-day analogy with Sukkot. Use integer day indices. -/

def window (p : Person) (start now : Nat) := p=«rabbi-elazar-b-pedat» ∧ start≤now ∧ now<start+7

theorem gap (s d : Nat) : (s≤d ∧ d<s+8) ∧ ¬window «rabbi-elazar-b-pedat» s d ↔ d=s+7 := by
  unfold window at *
  grind

theorem overlap (a b : Nat) (h : a≤b) : (∃ d, window «rabbi-elazar-b-pedat» a d ∧ window «rabbi-elazar-b-pedat» b d) ↔ window «rabbi-elazar-b-pedat» a b := by
  constructor
  · unfold window; grind
  · intro k; exact ⟨b,k,by unfold window; grind⟩

end Talmud.CalendarCompletion
