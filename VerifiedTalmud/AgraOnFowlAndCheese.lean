import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 104b:10–11. The Gemara identifies the first tanna as Rabbi Yose and adds that naming one’s source brings redemption, as Esther did. Agra, the father-in-law of Rabbi Abba, taught the rule and explained it himself. The second flag marks that one washed and wiped. -/
namespace Talmud.AgraOnFowlAndCheese
open Catalog

def paragraph10 : List String := ["אלא", "הא", "קמשמע", "לן", "מאן", "תנא", "קמא", "רבי", "יוסי", "כל", "האומר", "דבר", "בשם", "אומרו", "מביא", "גאולה", "לעולם", "שנאמר", "(אסתר", "ב,", "כב)", "ותאמר", "אסתר", "למלך", "בשם", "מרדכי"]
def paragraph11 : List String := ["תנא", "אגרא", "חמוה", "דרבי", "אבא", "עוף", "וגבינה", "נאכלין", "באפיקורן", "הוא", "תני", "לה", "והוא", "אמר", "לה", "בלא", "נטילת", "ידים", "ובלא", "קינוח", "הפה"]

def words : List String := paragraph10 ++ paragraph11
abbrev reporter : Person := «esther»
abbrev creditedTo (reportedInName : Bool) : Option Person := if reportedInName then some «mordekhai» else none
abbrev mayEat (fowlAndCheese washedAndWiped : Bool) := fowlAndCheese || washedAndWiped

def inPassage (p : Person) : Bool :=
  if p = «agra-father-in-law-of-rabbi-abba» then decide ((words.drop 27).take 4 = ["אגרא", "חמוה", "דרבי", "אבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 4 = ["תנא", "קמא", "רבי", "יוסי"]) else
  if p = «esther» then decide ((words.drop 22).take 2 = ["אסתר", "למלך"]) else
  if p = «mordekhai» then decide ((words.drop 25).take 1 = ["מרדכי"]) else
  false

theorem textualCase  :
    (inPassage «agra-father-in-law-of-rabbi-abba» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «esther» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 9).take 8 = ["כל", "האומר", "דבר", "בשם", "אומרו", "מביא", "גאולה", "לעולם"] ∧
     (words.drop 21).take 5 = ["ותאמר", "אסתר", "למלך", "בשם", "מרדכי"]) ∧
    (reporter = «esther» ∧ creditedTo true = some «mordekhai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «agra-father-in-law-of-rabbi-abba» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «esther» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 31).take 4 = ["עוף", "וגבינה", "נאכלין", "באפיקורן"] ∧
     (words.drop 41).take 6 = ["בלא", "נטילת", "ידים", "ובלא", "קינוח", "הפה"]) ∧
    (mayEat true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AgraOnFowlAndCheese
