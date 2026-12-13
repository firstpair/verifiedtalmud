import VerifiedTalmud.Catalog
/-! 12b:18–19. The comparison explicitly transfers responsibility. Two descriptions that agree on that coordinate still differ exactly when their benefit coordinates differ. Keeping responsibility fixed, extending the full pair of affirmative features requires the additional claim of permission to benefit. Abaye’s question challenges precisely that step. -/
namespace Talmud.YosefAndAbayeSeparateTwoFeaturesOfRedemption
open Catalog

def paragraph18 : List String := ["גמ׳", "אמר", "רב", "יוסף", "מ\"ט", "דר'", "אליעזר", "דכתיב", "(במדבר", "יח,", "טו)", "אך", "פדה", "תפדה", "וגו'", "מה", "בכור", "אדם", "חייב", "באחריותו", "אף", "בכור", "בהמה", "טמאה", "חייב", "באחריותו"]
def paragraph19 : List String := ["א\"ל", "אביי", "אי", "מה", "בכור", "אדם", "מותר", "בהנאה", "אף", "בכור", "בהמה", "טמאה", "מותר", "וכי", "תימא", "ה\"נ", "והתנן", "מת", "פטר", "חמור", "רבי", "אליעזר", "אומר", "יקבר", "מאי", "יקבר", "לאו", "דאסור", "בהנאה"]

def words : List String := paragraph18 ++ paragraph19
def transferred (liability benefit : Bool) := (liability,benefit)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 6).take 1 = ["אליעזר"]) else
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase (r x y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 5 = ["מה", "בכור", "אדם", "חייב", "באחריותו"] ∧
     (words.drop 20).take 6 = ["אף", "בכור", "בהמה", "טמאה", "חייב", "באחריותו"] ∧
     (words.drop 28).take 6 = ["אי", "מה", "בכור", "אדם", "מותר", "בהנאה"]) ∧
    (transferred r x ≠ transferred r y ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases x <;> cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 5 = ["אף", "בכור", "בהמה", "טמאה", "מותר"] ∧
     (words.drop 46).take 4 = ["רבי", "אליעזר", "אומר", "יקבר"] ∧
     (words.drop 52).take 3 = ["לאו", "דאסור", "בהנאה"]) ∧
    (transferred true b = transferred true true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YosefAndAbayeSeparateTwoFeaturesOfRedemption
