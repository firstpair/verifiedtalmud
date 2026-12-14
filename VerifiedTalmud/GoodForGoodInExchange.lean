import VerifiedTalmud.Catalog
/-! 9a:6–8. The first flag marks a consecrated animal and the second that its blemish preceded the consecration. By a fortiori from good for bad, which improves the animal yet is flogged; Rava instead derives it from the verse. -/
namespace Talmud.GoodForGoodInExchange
open Catalog

def paragraph6 : List String := ["מאי", "תלמודא", "אמר", "אביי", "נימא", "קרא", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "טוב", "ברע", "או", "רע", "בו", "בטוב", "אחרינא", "ל\"ל", "שמע", "מינה", "טוב", "מעיקרו", "עושה", "תמורה", "רע", "מעיקרו", "אין", "עושה", "תמורה"]
def paragraph7 : List String := ["רבא", "אמר", "תרווייהו", "טוב", "ייתורי", "מייתרי", "אם", "כן", "נכתוב", "קרא", "לא", "יחליפנו", "ולא", "ימיר", "אותו", "ברע", "או", "רע", "בו", "למה", "לי", "למכתב", "תרוייהו", "טוב", "חד", "טוב", "אפי'", "בטוב", "נמי", "כי", "ממיר", "לקי", "ואידך", "טוב", "מעיקרו", "עושה", "תמורה", "רע", "מעיקרו", "אין", "עושה", "תמורה"]
def paragraph8 : List String := ["ואביי", "אמר", "קל", "וחומר", "הוא", "ומה", "טוב", "ברע", "דעלויי", "קא", "מעלי", "ליה", "לקי", "טוב", "בטוב", "דכי", "הדדי", "נינהו", "לא", "כל", "שכן", "דלקי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev makesTemurah (consecrated blemishFirst : Bool) := consecrated && !blemishFirst
abbrev lashedFor (goodForBad goodForGood : Bool) := goodForBad || goodForGood

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 30).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (c b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 9 = ["טוב", "מעיקרו", "עושה", "תמורה", "רע", "מעיקרו", "אין", "עושה", "תמורה"]) ∧
    (makesTemurah c b = true ↔ c = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 85).take 9 = ["טוב", "בטוב", "דכי", "הדדי", "נינהו", "לא", "כל", "שכן", "דלקי"]) ∧
    (lashedFor false true = true ∧ (lashedFor a b = false ↔ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GoodForGoodInExchange
