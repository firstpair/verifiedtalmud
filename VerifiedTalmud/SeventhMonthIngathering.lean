import VerifiedTalmud.Catalog
/-! 7a:5–6. Number the months from Nisan as one. Iyar is then the second. Rav Ḥisda’s proof counts back from the month of ingathering. Six months precede the seventh. -/
namespace Talmud.SeventhMonthIngathering
open Catalog

def paragraph5 : List String := ["ואימא", "אייר", "בעינא", "אביב", "וליכא", "ואימא", "אדר", "בעינא", "רוב", "אביב", "וליכא", "מידי", "רוב", "אביב", "כתיב"]
def paragraph6 : List String := ["אלא", "אמר", "רב", "חסדא", "מהכא", "(ויקרא", "כג,", "לט)", "אך", "בחמשה", "עשר", "יום", "לחדש", "השביעי", "באספכם", "את", "תבואת", "הארץ", "איזהו", "חדש", "שיש", "בו", "אסיפה", "הוי", "אומר", "זה", "תשרי", "וקא", "קרי", "ליה", "שביעי"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 18).take 1 = ["חסדא"]) else
  false

theorem textualCase (n i t : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["ואימא", "אייר", "בעינא", "אביב", "וליכא"]) ∧
    (n = 1 → i = n + 1 → t = 7 → t - i = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t f : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 24).take 5 = ["בחמשה", "עשר", "יום", "לחדש", "השביעי"]) ∧
    (t = 7 → f + 6 = t → f = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeventhMonthIngathering
