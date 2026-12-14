import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:1. The flags say they kept silent from fear and that Shimon ben Shetach invoked the Master of thoughts against them. Gabriel came and struck them down. The first flag says the person is a king, the second that he would judge, be judged, testify or be testified about. A king does none of these, because of the danger. -/
namespace Talmud.ShimonBenShetachAndTheKing
open Catalog

def words : List String := ["נפנה", "לימינו", "כבשו", "פניהם", "בקרקע", "נפנה", "לשמאלו", "וכבשו", "פניהם", "בקרקע", "אמר", "להן", "שמעון", "בן", "שטח", "בעלי", "מחשבות", "אתם", "יבא", "בעל", "מחשבות", "ויפרע", "מכם", "מיד", "בא", "גבריאל", "וחבטן", "בקרקע", "ומתו", "באותה", "שעה", "אמרו", "מלך", "לא", "דן", "ולא", "דנין", "אותו", "לא", "מעיד", "ולא", "מעידין", "אותו:"]

abbrev struckDown (silentFromFear invoked : Bool) : Bool := silentFromFear && invoked
abbrev permittedRole (isKing judgingOrTestifying : Bool) : Bool := !isKing || !judgingOrTestifying

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 10).take 5 = ["אמר", "להן", "שמעון", "בן", "שטח"]) else
  if p = «gabriel» then decide ((words.drop 23).take 3 = ["מיד", "בא", "גבריאל"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 15).take 3 = ["בעלי", "מחשבות", "אתם"]) ∧
    (struckDown true true = true ∧ struckDown false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «gabriel» = true ∧
     (words.drop 32).take 6 = ["מלך", "לא", "דן", "ולא", "דנין", "אותו"]) ∧
    (permittedRole true true = false ∧ permittedRole false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShimonBenShetachAndTheKing
