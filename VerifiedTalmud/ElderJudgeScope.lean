import VerifiedTalmud.Catalog
/-! 45a:3–4. Rabbi Eliezer ben Yaakov reads elders as the Sanhedrin and judges as the king and High Priest. He has a namesake and is not linked. The Mishnah gives three for Rabbi Shimon and five for Rabbi Yehuda. The whole Sanhedrin is seventy-one. The first two numbers are from the Mishnah and not from the cited words. -/
namespace Talmud.ElderJudgeScope
open Catalog

def paragraph3 : List String := ["מתניתין", "דלא", "כר\"א", "בן", "יעקב", "דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "זקניך", "זו", "סנהדרין", "שופטיך", "זה", "מלך", "וכהן", "גדול", "מלך", "דכתיב", "(משלי", "כט,", "ד)", "מלך", "במשפט", "יעמיד", "ארץ", "כהן", "גדול", "דכתיב", "(דברים", "יז,", "ט)", "ובאת", "אל", "הכהנים", "הלוים", "ואל", "השופט", "אשר", "יהיה", "וגו'"]
def paragraph4 : List String := ["איבעיא", "להו", "רבי", "אליעזר", "בן", "יעקב", "במלך", "וכהן", "גדול", "הוא", "דפליג", "אבל", "בסנהדרי", "אי", "כרבי", "יהודה", "אי", "כרבי", "שמעון", "סבירא", "ליה", "או", "דלמא", "בסנהדרי", "נמי", "פליג", "עד", "דאיכא", "כולה", "סנהדרי"]

def words : List String := paragraph3 ++ paragraph4
abbrev required (sanhedrin king highPriest : Bool) := sanhedrin && king && highPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 57).take 3 = ["כרבי", "יהודה", "אי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 60).take 3 = ["כרבי", "שמעון", "סבירא"]) else
  false

theorem textualCase (s k h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 8 = ["זקניך", "זו", "סנהדרין", "שופטיך", "זה", "מלך", "וכהן", "גדול"]) ∧
    (required s k h = true ↔ s = true ∧ k = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> cases h <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 69).take 4 = ["עד", "דאיכא", "כולה", "סנהדרי"]) ∧
    (a = 3 → b = 5 → c = 71 → a < b ∧ b < c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElderJudgeScope
