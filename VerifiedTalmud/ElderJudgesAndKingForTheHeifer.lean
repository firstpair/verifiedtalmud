import VerifiedTalmud.Catalog
/-! 14b:2–3. His “your judges” adds the king and High Priest, two people. Rabbi Eliezer ben Yaakov is left unnamed since the catalog splits him into two entries. The Bool is the full Sanhedrin, the number those added. On Rabbi Yehuda’s view five judges measure, on Rabbi Shimon’s three; the question is whether he adds the king and priest only, or the full court as well. -/
namespace Talmud.ElderJudgesAndKingForTheHeifer
open Catalog

def paragraph2 : List String := ["מתניתין", "דלא", "כי", "האי", "תנא", "דתניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "(דברים", "כא,", "ב)", "ויצאו", "זקניך", "ושופטיך", "זקניך", "זו", "סנהדרין", "ושופטיך", "זה", "מלך", "וכהן", "גדול", "מלך", "דכתיב", "(משלי", "כט,", "ד)", "מלך", "במשפט", "יעמיד", "ארץ", "כהן", "גדול", "דכתיב", "(דברים", "יז,", "ט)", "ובאת", "אל", "הכהנים", "הלוים", "ואל", "השופט"]
def paragraph3 : List String := ["איבעיא", "להו", "רבי", "אליעזר", "בן", "יעקב", "בחדא", "פליג", "או", "בתרתי", "פליג", "במלך", "וכהן", "גדול", "פליג", "אבל", "בסנהדרי", "אי", "כר'", "יהודה", "אי", "כרבי", "שמעון", "או", "דילמא", "בסנהדרי", "נמי", "פליג", "דאמר", "כולה", "סנהדרי", "בעינן"]

def words : List String := paragraph2 ++ paragraph3
abbrev measurers (fullSanhedrin : Bool) (kingAndPriest : Nat) : Nat := (if fullSanhedrin then 71 else 5) + kingAndPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 65).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 68).take 1 = ["שמעון"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 5 = ["ושופטיך", "זה", "מלך", "וכהן", "גדול"]) ∧
    (measurers false 2 = 7 ∧ measurers true 2 = 73 ∧ measurers false 0 + k = 5 + k) := by
  refine ⟨by decide, ?_⟩
  simp [measurers] <;> (try split) <;> omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 60).take 4 = ["פליג", "אבל", "בסנהדרי", "אי"]) ∧
    (measurers true k = measurers false k + 66) := by
  refine ⟨by decide, ?_⟩
  simp [measurers] <;> (try split) <;> omega

end Talmud.ElderJudgesAndKingForTheHeifer
