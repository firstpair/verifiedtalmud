import VerifiedTalmud.Catalog
/-! 37a:3–5. The first flag selects Rabbi Yosei’s view; the second says the parties stipulated in advance. Ulla pairs Rabbi Meir with Rabbi Yehuda as permitting and Rabbi Yosei with Rabbi Shimon as prohibiting. Rabba answers that there the women stipulated in advance, and with a stipulation the choice is valid on every view. -/
namespace Talmud.UllaPairsTheSagesOnRetroactiveChoice
open Catalog

def paragraph3 : List String := ["עולא", "זוזי", "זוזי", "קתני", "דברי", "רבי", "מאיר", "ור'", "יהודה", "ר'", "יוסי", "ור'", "שמעון", "אוסרין"]
def paragraph4 : List String := ["וסבר", "ר'", "יוסי", "אין", "ברירה", "והתנן", "רבי", "יוסי", "אומר", "שתי", "נשים", "שלקחו", "את", "קיניהן", "בעירוב", "או", "שנתנו", "קיניהן", "לכהן", "איזהו", "שירצה", "כהן", "יקריב", "עולה", "ולאיזה", "שירצה", "יקריב", "חטאת"]
def paragraph5 : List String := ["אמר", "רבה", "התם", "כשהתנו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev retroactiveChoiceAllowed (yoseView stipulated : Bool) : Bool := !yoseView || stipulated

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["עולא", "זוזי", "זוזי"]) else
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["ור'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 4 = ["רבי", "יוסי", "אומר", "שתי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["ור'", "שמעון", "אוסרין"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 42).take 3 = ["אמר", "רבה", "התם"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 5 = ["ר'", "יוסי", "ור'", "שמעון", "אוסרין"]) ∧
    (retroactiveChoiceAllowed true false = false ∧ retroactiveChoiceAllowed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 42).take 4 = ["אמר", "רבה", "התם", "כשהתנו"]) ∧
    (retroactiveChoiceAllowed y true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.UllaPairsTheSagesOnRetroactiveChoice
