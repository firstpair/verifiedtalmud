import VerifiedTalmud.Catalog
/-! 25b:6–7. Take one, two and three handbreadths for dry, medium and worked soil. Apply the stated ratio of three handbreadths from below for each one from above. The Gemara also cites a ratio of two for other soil. -/
namespace Talmud.RainDepthMeasures
open Catalog

def paragraph6 : List String := ["ת\"ר", "עד", "מתי", "יהו", "הגשמים", "יורדין", "והצבור", "פוסקין", "מתעניתם", "כמלא", "ברך", "המחרישה", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "בחרבה", "טפח", "בבינונית", "טפחיים", "בעבודה", "שלשה", "טפחים"]
def paragraph7 : List String := ["תניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "אין", "לך", "טפח", "מלמעלה", "שאין", "תהום", "יוצא", "לקראתו", "שלשה", "טפחים", "והא", "תניא", "טפחיים", "לא", "קשיא", "כאן", "בעבודה", "כאן", "בשאינה", "עבודה"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["מאיר"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 26).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (d m w : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 17).take 4 = ["בחרבה", "טפח", "בבינונית", "טפחיים"]) ∧
    (d = 1 → m = 2 → w = 3 → d < m ∧ m < w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (deep n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 30).take 10 = ["אין", "לך", "טפח", "מלמעלה", "שאין", "תהום", "יוצא", "לקראתו", "שלשה", "טפחים"]) ∧
    (deep = 3 * n → deep + n = 4 * n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RainDepthMeasures
