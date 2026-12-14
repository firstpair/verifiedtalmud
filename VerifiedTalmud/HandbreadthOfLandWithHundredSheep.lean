import VerifiedTalmud.Catalog
/-! 26b:5–7. The first flag marks the handbreadth of land, the second the movables given along with it. Rav Yehuda reports it in Rav’s name (א״ר); Rav is not named here. The first flag marks real sheep and barrels; the second marks that he could have transferred them by exchange (ḥalipin), as the Gemara says he would have done. So the gift was of their value in money. -/
namespace Talmud.HandbreadthOfLandWithHundredSheep
open Catalog

def paragraph5 : List String := ["ת\"ש", "דאמר", "רב", "יהודה", "א\"ר", "מעשה", "באדם", "אחד", "שחלה", "בירושלים", "כרבי", "אליעזר", "ואמרי", "לה", "בריא", "היה", "כרבנן"]
def paragraph6 : List String := ["שהיו", "לו", "מטלטלין", "הרבה", "וביקש", "ליתנם", "במתנה", "אמרו", "לו", "אין", "לו", "תקנה", "עד", "שיקנם", "ע\"ג", "קרקע", "מה", "עשה", "הלך", "ולקח", "בית", "רובע", "סמוך", "לירושלים", "ואמר", "טפח", "על", "טפח", "לפלוני", "ועמו", "מאה", "צאן", "ומאה", "חביות", "ומת", "וקיימו", "חכמים", "את", "דבריו", "ואי", "אמרת", "בעינן", "צבורים", "טפח", "על", "טפח", "למאי", "חזי"]
def paragraph7 : List String := ["הכא", "במאי", "עסקינן", "לדמי", "ה\"נ", "מסתברא", "דאי", "ס\"ד", "מאה", "צאן", "ומאה", "חביות", "ממש", "ניקנינהו", "ניהליה", "בחליפין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev giftByLand (landGiven movablesWithIt : Bool) := landGiven && movablesWithIt
abbrev wouldUseExchange (actualAnimals exchangeAvailable : Bool) := actualAnimals && exchangeAvailable

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 3 = ["כרבי", "אליעזר", "ואמרי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 41).take 15 = ["ואמר", "טפח", "על", "טפח", "לפלוני", "ועמו", "מאה", "צאן", "ומאה", "חביות", "ומת", "וקיימו", "חכמים", "את", "דבריו"]) ∧
    (giftByLand true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 65).take 4 = ["הכא", "במאי", "עסקינן", "לדמי"]) ∧
    (wouldUseExchange a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HandbreadthOfLandWithHundredSheep
