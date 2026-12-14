import VerifiedTalmud.Catalog
/-! 12b:6–7. The first flag marks an intentional act, the second defilement of the Temple or its sacred foods. Code transgressions as one and sins as two: the first are acts of rebellion, the second unwitting acts. The king of Moab in the proof verse is not a catalog person here. -/
namespace Talmud.RebellionsAndErrors
open Catalog

def paragraph6 : List String := ["\"ועל", "זדון", "טומאת", "מקדש", "וקדשיו", "שעיר", "הנעשה", "בפנים", "כו'\"", "מנהני", "מילי"]
def paragraph7 : List String := ["דת\"ר", "(ויקרא", "טז,", "טז)", "וכפר", "על", "הקדש", "מטומאות", "בני", "ישראל", "וגו'", "פשעים", "אלו", "המרדים", "וכן", "הוא", "אומר", "(מלכים", "ב", "ג,", "ז)", "מלך", "מואב", "פשע", "בי", "ואומר", "(מלכים", "ב", "ח,", "כב)", "אז", "תפשע", "לבנה", "בעת", "ההיא", "חטאות", "אלו", "השגגות", "וכן", "הוא", "אומר", "(ויקרא", "ד,", "ב)", "נפש", "כי", "תחטא", "בשגגה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev innerGoatAtones (intentional templeDefilement : Bool) := intentional && templeDefilement
abbrev term (rebellious : Bool) : Nat := if rebellious then 1 else 2

theorem textualCase (i t : Bool) :
    ((words.drop 1).take 7 = ["זדון", "טומאת", "מקדש", "וקדשיו", "שעיר", "הנעשה", "בפנים"]) ∧
    (innerGoatAtones i t = true ↔ (i = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

theorem consequence  :
    ((words.drop 22).take 3 = ["פשעים", "אלו", "המרדים"] ∧
     (words.drop 46).take 3 = ["חטאות", "אלו", "השגגות"]) ∧
    (term true = 1 ∧ term false = 2 ∧ term true ≠ term false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebellionsAndErrors
