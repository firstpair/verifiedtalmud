import VerifiedTalmud.Catalog
/-! 21a:2–5. The flags say whether witnesses signed, whether it came from a third party, and whether it appeared after the bill was signed. It is ratified through its signatories. -/
namespace Talmud.SimponWithoutWitnesses
open Catalog

def paragraph2 : List String := ["ת\"ש", "סמפון", "שיש", "עליו", "עדים", "כשר", "מאי", "עדים", "עדי", "קיום"]
def paragraph3 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "ושאין", "עליו", "עדים", "פסול", "מאי", "אין", "עליו", "עדים", "אילימא", "דליכא", "עלויה", "עדים", "כלל", "צריכא", "למימר", "דפסול", "אלא", "לאו", "עדי", "קיום"]
def paragraph4 : List String := ["גופא", "סמפון", "שיש", "עליו", "עדי'", "יתקיים", "בחותמיו", "אין", "עליו", "עדים", "ויוצא", "מתחת", "ידי", "שליש", "או", "שיוצא", "לאחר", "חיתום", "שטרות", "כשר"]
def paragraph5 : List String := ["יוצא", "מתחת", "ידי", "שליש", "דהא", "הימניה", "מלוה", "לשליש", "יוצא", "לאחר", "חיתום", "שטרות", "נמי", "דאי", "לאו", "דפריע", "לא", "הוה", "מרע", "ליה", "לשטריה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev valid2235 (witnesses thirdParty afterSignatures : Bool) := witnesses || thirdParty || afterSignatures

theorem textualCase (t a : Bool) :
    ((words.drop 42).take 13 = ["אין", "עליו", "עדים", "ויוצא", "מתחת", "ידי", "שליש", "או", "שיוצא", "לאחר", "חיתום", "שטרות", "כשר"]) ∧
    (valid2235 false t a = true ↔ t = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence  :
    ((words.drop 36).take 6 = ["סמפון", "שיש", "עליו", "עדי'", "יתקיים", "בחותמיו"]) ∧
    (valid2235 true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimponWithoutWitnesses
