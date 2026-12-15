import VerifiedTalmud.Catalog
/-! 16b:5–6. The flags mark the view that the decree covers all impurities and the fear that the broken vessel is not immersed with enough water to purify it. Abaye explains the decree by that fear. The flags mark immersion on the same day and a vessel that was repaired. Rava fears that people would say that same-day immersion suffices for it. -/
namespace Talmud.DecreeOnMetalVesselsAbayeAndRava
open Catalog

def paragraph5 : List String := ["אלא", "למאן", "דאמר", "לכל", "הטומאות", "אמרו", "מאי", "איכא", "למימר", "אמר", "אביי", "גזירה", "שמא", "לא", "יקבנו", "בכדי", "טהרתו"]
def paragraph6 : List String := ["רבא", "אמר", "גזירה", "שמא", "יאמרו", "טבילה", "בת", "יומא", "עולה", "לה", "מאי", "בינייהו.", "א\"ב", "דרצפינהו", "מרצף:"]

def words : List String := paragraph5 ++ paragraph6
abbrev abayeDecree (allImpurities mightImmerseShort : Bool) : Bool := allImpurities && mightImmerseShort
abbrev ravaDecree (sameDayImmersion repairedVessel : Bool) : Bool := sameDayImmersion && repairedVessel

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 17).take 1 = ["רבא"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["גזירה", "שמא", "לא", "יקבנו", "בכדי", "טהרתו"]) ∧
    (abayeDecree a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (d r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 8 = ["גזירה", "שמא", "יאמרו", "טבילה", "בת", "יומא", "עולה", "לה"]) ∧
    (ravaDecree d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.DecreeOnMetalVesselsAbayeAndRava
