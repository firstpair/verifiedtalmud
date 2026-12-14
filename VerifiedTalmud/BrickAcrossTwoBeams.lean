import VerifiedTalmud.Catalog
/-! 14a:7–8. The flags mark that together they hold a brick and that the brick lies across its width of a handbreadth. Then no other beam is needed. The flags mark that the beams hold the brick lengthwise and that this measures three handbreadths. He requires both. He is written רשב״ג, an abbreviation, so he is not named. -/
namespace Talmud.BrickAcrossTwoBeams
open Catalog

def paragraph7 : List String := ["וכן", "ב'", "קורות", "המתאימות", "לא", "בזו", "כדי", "לקבל", "אריח", "ולא", "בזו", "כדי", "לקבל", "אריח", "אם", "מקבלות", "אריח", "לרחבו", "טפח", "אין", "צריך", "להביא", "קורה", "אחרת", "ואם", "לאו", "צריך", "להביא", "קורה", "אחרת"]
def paragraph8 : List String := ["רשב\"ג", "אומר", "אם", "מקבלת", "אריח", "לארכו", "שלשה", "אין", "צריך", "להביא", "קורה", "אחרת", "ואם", "לאו", "צריך", "להביא", "קורה", "אחרת"]

def words : List String := paragraph7 ++ paragraph8
abbrev noOtherBeam (holdsBrick widthTefach : Bool) : Bool := holdsBrick && widthTefach
abbrev noOtherBeamLength (holdsLength threeTefachim : Bool) : Bool := holdsLength && threeTefachim

theorem textualCase (h w : Bool) :
    ((words.drop 16).take 2 = ["אריח", "לרחבו"]) ∧
    (noOtherBeam h w = true ↔ h = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (h t : Bool) :
    ((words.drop 34).take 3 = ["אריח", "לארכו", "שלשה"]) ∧
    (noOtherBeamLength h t = true ↔ h = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.BrickAcrossTwoBeams
