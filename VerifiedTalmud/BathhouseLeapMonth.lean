import VerifiedTalmud.Catalog
/-! 105a:2–3. The rent was stated both as twelve gold dinars a year and as one a month. In a leap year the two statements differ by one month’s rent. Count the month’s rent as two halves of a dinar. -/
namespace Talmud.BathhouseLeapMonth
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "רבי", "אבא", "בר", "ממל", "אמר", "רב", "חולקין", "עליו", "חביריו", "על", "בן", "ננס", "מאי", "קא", "משמע", "לן", "תנינא", "מעשה", "בציפורי", "באחד", "ששכר", "מרחץ", "מחבירו", "בשנים", "עשר", "זהובים", "לשנה", "דינר", "זהב", "לחדש"]
def paragraph3 : List String := ["ובא", "מעשה", "לפני", "רבן", "שמעון", "בן", "גמליאל", "ולפני", "רבי", "יוסי", "ואמרו", "יחלוקו", "את", "חדש", "העיבור"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 2).take 4 = ["רבי", "אבא", "בר", "ממל"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "חולקין"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 35).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 40).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (y m : Nat) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 7 = ["בשנים", "עשר", "זהובים", "לשנה", "דינר", "זהב", "לחדש"]) ∧
    (y = 12 → m = 1 → 13 * m - y = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Nat) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 43).take 4 = ["יחלוקו", "את", "חדש", "העיבור"]) ∧
    (h + h = 2 → h = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BathhouseLeapMonth
