import VerifiedTalmud.Catalog
/-! 22b:17–19. The runner is carrying the specified measure of wheat. The question about Rabbi Yehuda in the next paragraph is an inference about authorship. The answer invokes Joshua’s particular allocation of roads according to convenience. It leaves the rule elsewhere open. -/
namespace Talmud.ThePathsAssignedByJoshua
open Catalog

def paragraph17 : List String := ["ואיזהו", "שבילי", "בית", "גילגול", "אמרי", "דבי", "ר'", "ינאי", "כל", "שאין", "העבד", "יכול", "ליטול", "סאה", "של", "חיטין", "וירוץ", "לפני", "סרדיוט"]
def paragraph18 : List String := ["מני", "אילימא", "רבנן", "השתא", "ומה", "התם", "דניחא", "תשמישתא", "אמרי", "רבנן", "לא", "אתו", "רבים", "ומבטלי", "לה", "מחיצתא", "הכא", "דלא", "ניחא", "תשמישתא", "לא", "כל", "שכן", "אלא", "לאו", "רבי", "יהודה", "היא"]
def paragraph19 : List String := ["א\"ל", "שבילי", "בית", "גילגול", "קאמרת", "יהושע", "אוהב", "ישראל", "היה", "עמד", "ותיקן", "להם", "דרכים", "וסרטיא", "כל", "היכא", "דניחא", "תשמישתא", "מסרה", "לרבים", "כל", "היכא", "דלא", "ניחא", "תשמישתא", "מסרה", "ליחיד:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev difficult148 (canRun : Bool) := !canRun
abbrev assigned148 (convenient : Bool) := if convenient then "public" else "individual"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 6).take 2 = ["ר'", "ינאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 2 = ["רבי", "יהודה"]) else
  if p = «joshua» then decide ((words.drop 52).take 1 = ["יהושע"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 8).take 11 = ["כל", "שאין", "העבד", "יכול", "ליטול", "סאה", "של", "חיטין", "וירוץ", "לפני", "סרדיוט"]) ∧
    (difficult148 r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 52).take 4 = ["יהושע", "אוהב", "ישראל", "היה"] ∧
     (words.drop 61).take 13 = ["כל", "היכא", "דניחא", "תשמישתא", "מסרה", "לרבים", "כל", "היכא", "דלא", "ניחא", "תשמישתא", "מסרה", "ליחיד:"]) ∧
    (assigned148 c = "individual" ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThePathsAssignedByJoshua
