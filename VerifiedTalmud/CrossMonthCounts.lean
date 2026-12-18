import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrossMonthCounts
open Catalog

/- SOURCE: Niddah 38a:15–17.
MODELING: Encode only the two stated three-day combinations under Tarfon's rule as transmitted by Yehuda. Earlier counts days in the eighth month and later in the ninth. This is textual accounting only. -/

def table (p : Person) (earlier : Nat) (later : Nat) (classified : Prop) := p=«rabbi-tarfon» ∧ ((earlier=2 ∧ later=1 ∧ classified) ∨ (earlier=1 ∧ later=2 ∧ ¬classified))

def attribution15 : List String := ["ר'", "יהודה", "אומר", "דיה", "וכו'", "תניא", "רבי", "יהודה", "אומר", "משום", "רבי", "טרפון", "דיה", "חדשה", "ויש", "בדבר", "להקל", "ולהחמיר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution15.drop 5).take 3 = ["תניא", "רבי", "יהודה"]) else
  false

theorem totalCannotClassify (earlier : Nat) (later : Nat) (classified : Prop) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (table «rabbi-tarfon» earlier later classified → earlier+later=3 ∧ (classified ↔ earlier>later)) := by
  refine ⟨by decide, ?_⟩
  unfold table at *
  grind

theorem reversingTheCounts (earlier : Nat) (later : Nat) (classified : Prop) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (table «rabbi-tarfon» earlier later classified → table «rabbi-tarfon» later earlier (¬classified) ∧ ¬table «rabbi-tarfon» later earlier classified) := by
  refine ⟨by decide, ?_⟩
  unfold table at *
  grind

end Talmud.CrossMonthCounts
