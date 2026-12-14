import VerifiedTalmud.Catalog
/-! 75a:13–14. He holds liable one who admits out of fear of witnesses. One who admits of his own accord is exempt even for him. His admission obligated him in the principal, so he stays exempt from the fine. Rav Hamnuna, who says this, has namesakes and is not linked. -/
namespace Talmud.AdmissionBeforeWitnesses
open Catalog

def paragraph13 : List String := ["אמר", "לך", "רב", "אנא", "דאמרי", "אפי'", "לרבי", "אלעזר", "בר'", "שמעון", "עד", "כאן", "לא", "קאמר", "ר'", "אלעזר", "בר'", "שמעון", "התם", "אלא", "משום", "דקא", "מודי", "מחמת", "ביעתותא", "דעדים", "אבל", "הכא", "דמודה", "מעצמו", "אפי'", "ר'", "אלעזר", "בר'", "שמעון", "מודה"]
def paragraph14 : List String := ["אמר", "רב", "המנונא", "מסתברא", "מילתיה", "דרב", "באומר", "גנבתי", "ובאו", "עדים", "שגנב", "פטור", "שהרי", "חייב", "עצמו", "בקרן"]

def words : List String := paragraph13 ++ paragraph14
abbrev exempt (admittedFreely : Bool) := admittedFreely
abbrev exemptFromFine (obligatedPrincipal witnessesLater : Bool) := obligatedPrincipal

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["אמר", "לך", "רב", "אנא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 6).take 2 = ["לרבי", "אלעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 28).take 2 = ["דמודה", "מעצמו"]) ∧
    (exempt a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 48).take 4 = ["שהרי", "חייב", "עצמו", "בקרן"]) ∧
    (exemptFromFine true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AdmissionBeforeWitnesses
