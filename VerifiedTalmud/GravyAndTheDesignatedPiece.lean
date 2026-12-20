import VerifiedTalmud.Catalog
/-! 52a:1. Limit the test to these products in the initial dispute. The broad reading includes them under a general vow about meat. On the narrower reading even taste is insufficient without identifying the meat. Use the response to Rabbi Yehuda. For eggs cooked with designated meat the narrow mixture rule suffices precisely if the flavor of that piece is perceptible. -/
namespace Talmud.GravyAndTheDesignatedPiece
open Catalog

def words : List String := ["מותר", "ברוטב", "ובקיפה", "ור'", "יהודה", "אוסר"]
def context52ap2 : List String := ["אמר", "רבי", "יהודה", "מעשה", "ואסר", "עלינו", "רבי", "טרפון", "בביצים", "שנתבשלו", "עמו", "אמרו", "לו", "כן", "הדבר", "אימתי", "בזמן", "שיאמר", "בשר", "זה", "עלי", "שהנודר", "מן", "הדבר", "ונתערב", "באחר", "אם", "יש", "בו", "בנותן", "טעם", "אסור"]
def context51bp9 : List String := ["מתני׳", "הנודר", "מן", "החלב", "מותר", "בקום", "ור'", "יוסי", "אוסר", "מן", "הקום", "מותר", "בחלב", "אבא", "שאול", "אומר", "הנודר", "מן", "הגבינה", "אסור", "בה", "בין", "מלוחה", "וטפלה", "הנודר", "מן", "הבשר"]


def covers (broad identified taste : Bool) := broad || (identified && taste)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["ור'", "יהודה"]) else
  if p = «rabbi-tarfon» then decide ((context52ap2.drop 6).take 2 = ["רבי", "טרפון"]) else
  false

theorem gravy (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context51bp9.drop 24).take 3 = ["הנודר", "מן", "הבשר"] ∧
     (words.drop 0).take 3 = ["מותר", "ברוטב", "ובקיפה"]) ∧
    (covers true false t = true ∧ covers false false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem eggs (i t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (context52ap2.drop 16).take 5 = ["בזמן", "שיאמר", "בשר", "זה", "עלי"] ∧
     (words.drop 3).take 3 = ["ור'", "יהודה", "אוסר"]) ∧
    (covers false i t = covers true false t ↔ i = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.GravyAndTheDesignatedPiece
