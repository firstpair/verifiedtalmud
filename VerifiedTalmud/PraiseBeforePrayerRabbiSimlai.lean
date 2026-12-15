import VerifiedTalmud.Catalog
/-! 7b:17–18. The verses fit neither Sage precisely, so they decide nothing. The first flag marks praise set out first, the second a request after it. One should first set out God’s praise and then pray, as Moses did. -/
namespace Talmud.PraiseBeforePrayerRabbiSimlai
open Catalog

def paragraph17 : List String := ["מכדי", "קראי", "לא", "כמר", "דייקי", "ולא", "כמר", "דייקי", "במאי", "קמיפלגי"]
def paragraph18 : List String := ["כדדריש", "ר'", "שמלאי", "[דדריש", "ר'", "שמלאי]", "לעולם", "יסדר", "אדם", "שבחו", "של", "מקום", "ואח\"כ", "יתפלל", "מנלן", "ממשה", "רבינו", "דכתיב", "(דברים", "ג,", "כד)", "ה'", "אלהים", "אתה", "החלות", "להראות", "את", "עבדך", "וגו'", "וכתיב", "בתריה", "אעברה", "נא", "ואראה", "את", "הארץ", "הטובה"]

def words : List String := paragraph17 ++ paragraph18
abbrev decides (fitsFirst fitsSecond : Bool) : Bool := fitsFirst != fitsSecond
abbrev properOrder (praiseFirst requestAfter : Bool) : Bool := praiseFirst && requestAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 11).take 2 = ["ר'", "שמלאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 0).take 8 = ["מכדי", "קראי", "לא", "כמר", "דייקי", "ולא", "כמר", "דייקי"]) ∧
    (decides false false = false ∧ decides true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 16).take 8 = ["לעולם", "יסדר", "אדם", "שבחו", "של", "מקום", "ואח\"כ", "יתפלל"]) ∧
    (properOrder true true = true ∧ properOrder false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PraiseBeforePrayerRabbiSimlai
