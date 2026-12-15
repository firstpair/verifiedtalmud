import VerifiedTalmud.Catalog
/-! 77a:11–12. Record susceptibility as food followed by carcass status for the placenta found within. Even partial emergence counts. Keep permission and actual designation distinct. -/
namespace Talmud.PlacentaFoodStatusAndEmergence
open Catalog

def paragraph11 : List String := ["מתני׳", "השוחט", "את", "הבהמה", "ומצא", "בה", "שליא", "נפש", "היפה", "תאכלנה", "ואינה", "מטמאה", "לא", "טומאת", "אוכלין", "ולא", "טומאת", "נבלות", "חישב", "עליה", "מטמאה", "טומאת", "אוכלין", "אבל", "לא", "טומאת", "נבלות"]
def paragraph12 : List String := ["שליא", "שיצתה", "מקצתה", "אסורה", "באכילה", "סימן", "ולד", "באשה", "וסימן", "ולד", "בבהמה"]

def words : List String := paragraph11 ++ paragraph12
abbrev susceptible (designated : Bool) := (designated, false)
abbrev edible (slaughter emerged : Bool) := slaughter && !emerged

theorem textualCase (d : Bool) :
    ((words.drop 10).take 8 = ["ואינה", "מטמאה", "לא", "טומאת", "אוכלין", "ולא", "טומאת", "נבלות"] ∧
     (words.drop 18).take 9 = ["חישב", "עליה", "מטמאה", "טומאת", "אוכלין", "אבל", "לא", "טומאת", "נבלות"]) ∧
    ((susceptible d).1 = d ∧ (susceptible d).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    ((words.drop 7).take 3 = ["נפש", "היפה", "תאכלנה"] ∧
     (words.drop 27).take 5 = ["שליא", "שיצתה", "מקצתה", "אסורה", "באכילה"]) ∧
    ((edible true e = true ∧ (susceptible false).1 = false) ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PlacentaFoodStatusAndEmergence
