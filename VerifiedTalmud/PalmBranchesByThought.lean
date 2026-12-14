import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50a:10–11. The first flag marks a house of feasting or mourning, where people are preoccupied. There designation by thought sufficed. Outside those cases the branches must be tied beforehand. -/
namespace Talmud.PalmBranchesByThought
open Catalog

def paragraph10 : List String := ["ומאן", "תנא", "דפליג", "עליה", "דרשב\"ג", "רבי", "חנינא", "בן", "עקיבא", "דכי", "אתא", "רב", "דימי", "אמר", "זעירי", "א\"ר", "חנינא", "פעם", "אחת", "הלך", "רבי", "חנינא", "בן", "עקיבא", "למקום", "אחד", "ומצא", "חריות", "של", "דקל", "שגדרום", "לשום", "עצים", "ואמר", "להם", "לתלמידיו", "צאו", "וחשבו", "כדי", "שנשב", "עליהן", "למחר", "ולא", "ידענא", "אי", "בית", "המשתה", "הוה", "אי", "בית", "האבל", "הוה"]
def paragraph11 : List String := ["מדקאמר", "אי", "בית", "המשתה", "הוה", "אי", "בית", "האבל", "הוה", "דוקא", "בית", "האבל", "או", "בית", "המשתה", "דטרידי", "אבל", "הכא", "קשר", "אין", "לא", "קשר", "לא"]

def words : List String := paragraph10 ++ paragraph11
abbrev usable (preoccupiedHouse thought tied : Bool) := if preoccupiedHouse then thought else tied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-akiva» then decide ((words.drop 19).take 5 = ["הלך", "רבי", "חנינא", "בן", "עקיבא"]) else
  if p = «rav-dimi» then decide ((words.drop 10).take 3 = ["אתא", "רב", "דימי"]) else
  if p = «zeiri» then decide ((words.drop 13).take 2 = ["אמר", "זעירי"]) else
  false

theorem textualCase (t k : Bool) :
    (inPassage «rabbi-hanina-b-akiva» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 36).take 6 = ["צאו", "וחשבו", "כדי", "שנשב", "עליהן", "למחר"]) ∧
    (usable true t k = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem consequence (t k : Bool) :
    (inPassage «rabbi-hanina-b-akiva» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 68).take 7 = ["אבל", "הכא", "קשר", "אין", "לא", "קשר", "לא"]) ∧
    (usable false t k = k) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

end Talmud.PalmBranchesByThought
