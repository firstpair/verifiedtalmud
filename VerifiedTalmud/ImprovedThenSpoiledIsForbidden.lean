import VerifiedTalmud.Catalog
/-! 68b:1–3. The first flag records that it spoiled the dish from the start; the second follows Rabbi Shimon. Where it first improved the dish, all forbid. Rabbi Ḥagga, whom Ulla answered, is not named. They disagree when it spoiled the dish from the start. Ulla’s answer and Rabbi Zeira’s principle frame the discussion. -/
namespace Talmud.ImprovedThenSpoiledIsForbidden
open Catalog

def paragraph1 : List String := ["כדרבי", "זירא", "ת\"ש", "מסיפא", "היין", "שנפל", "לתוך", "עדשים", "וחומץ", "שנפל", "לתוך", "גריסין", "אסור", "ור\"ש", "מתיר", "והא", "ה\"נ", "דפגם", "מעיקרא", "ופליגי"]
def paragraph2 : List String := ["וכי", "תימא", "ה\"נ", "כדשני", "ליה", "עולא", "לרבי", "חגא", "כשהשביח", "ולבסוף", "פגם", "ומי", "פליגי", "כשהשביח", "ולבסוף", "פגם", "והא", "קתני", "נפל", "של", "תרומה", "תחלה", "דברי", "הכל", "אסור"]
def paragraph3 : List String := ["אלא", "לאו", "ש\"מ", "בפגם", "מעיקרא", "מחלוקת", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forbidden (spoiledFromStart shimonView : Bool) := !(spoiledFromStart && shimonView)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["כדרבי", "זירא"]) else
  if p = «ulla» then decide ((words.drop 25).take 3 = ["עולא", "לרבי", "חגא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 38).take 7 = ["נפל", "של", "תרומה", "תחלה", "דברי", "הכל", "אסור"]) ∧
    (forbidden false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 45).take 6 = ["אלא", "לאו", "ש\"מ", "בפגם", "מעיקרא", "מחלוקת"]) ∧
    (forbidden true true = false ∧ forbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImprovedThenSpoiledIsForbidden
