import VerifiedTalmud.Catalog

namespace Talmud.CrossMonthCounts
open Catalog

/- SOURCE: Niddah 38a:15–17.
MODELING: Encode only the two stated three-day combinations under Tarfon's rule as transmitted by Yehuda. Earlier counts days in the eighth month and later in the ninth. This is textual accounting only. -/

def table (p : Person) (earlier : Nat) (later : Nat) (classified : Prop) := p=«rabbi-tarfon» ∧ ((earlier=2 ∧ later=1 ∧ classified) ∨ (earlier=1 ∧ later=2 ∧ ¬classified))

theorem totalCannotClassify (earlier : Nat) (later : Nat) (classified : Prop) : table «rabbi-tarfon» earlier later classified → earlier+later=3 ∧ (classified ↔ earlier>later) := by
  unfold table at *
  grind

theorem reversingTheCounts (earlier : Nat) (later : Nat) (classified : Prop) : table «rabbi-tarfon» earlier later classified → table «rabbi-tarfon» later earlier (¬classified) ∧ ¬table «rabbi-tarfon» later earlier classified := by
  unfold table at *
  grind

end Talmud.CrossMonthCounts
