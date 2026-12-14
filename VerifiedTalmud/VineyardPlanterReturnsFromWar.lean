import VerifiedTalmud.Catalog
/-! 43b:2–4. The first flag marks one who planted it himself, the second one who acquired it otherwise; “that has planted” includes both. At least five fruit trees are needed; barren trees do not count. -/
namespace Talmud.VineyardPlanterReturnsFromWar
open Catalog

def paragraph2 : List String := ["אפילו", "תימא", "רבי", "יוסי", "הגלילי", "כגון", "דעבד", "תשובה", "ויהב", "דמי", "אי", "הכי", "הוה", "ליה", "לוקח", "וליהדר", "כיון", "דמעיקרא", "בתורת", "גזילה", "אתא", "לידיה", "לא"]
def paragraph3 : List String := ["(דברים", "כ,", "ו)", "ומי", "האיש", "אשר", "נטע", "כרם", "כו'", "תנו", "רבנן", "אשר", "נטע", "אין", "לי", "אלא", "נטע", "לקח", "וירש", "וניתן", "לו", "במתנה", "מנין", "תלמוד", "לומר", "ומי", "האיש", "אשר", "נטע"]
def paragraph4 : List String := ["כרם", "אין", "לי", "אלא", "כרם", "מנין", "לרבות", "חמשה", "אילני", "מאכל", "ואפילו", "משאר", "מינין", "תלמוד", "לומר", "אשר", "נטע", "יכול", "שאני", "מרבה", "הנוטע", "ארבעה", "אילני", "מאכל", "וחמשה", "אילני", "סרק", "תלמוד", "לומר", "כרם"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev returns (planted acquiredOtherwise : Bool) := planted || acquiredOtherwise
abbrev countsAsVineyard (fruitTrees : Nat) : Prop := 5 ≤ fruitTrees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 40).take 6 = ["לקח", "וירש", "וניתן", "לו", "במתנה", "מנין"]) ∧
    (returns false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 72).take 7 = ["הנוטע", "ארבעה", "אילני", "מאכל", "וחמשה", "אילני", "סרק"]) ∧
    (f = 4 → ¬ countsAsVineyard f) := by
  refine ⟨by decide, ?_⟩
  unfold countsAsVineyard
  omega

end Talmud.VineyardPlanterReturnsFromWar
