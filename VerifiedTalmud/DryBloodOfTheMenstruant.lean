import VerifiedTalmud.Catalog
/-! 22a:12–13. The flags mark blood that was wet at first and blood that is dry now. The open case is blood dry from the start. Blood that was wet and then dried imparts impurity. -/
namespace Talmud.DryBloodOfTheMenstruant
open Catalog

def paragraph12 : List String := ["בעא", "מיניה", "ר'", "יוסי", "ברבי", "חנינא", "מרבי", "אלעזר", "דם", "יבש", "מהו", "(ויקרא", "טו,", "כה)", "כי", "יזוב", "זוב", "דמה", "אמר", "רחמנא", "עד", "דמידב", "דייב", "ליה", "לח", "אין", "יבש", "לא", "או", "דלמא", "האי", "כי", "יזוב", "זוב", "דמה", "אורחא", "דמילתא", "היא", "ולעולם", "אפילו", "יבש", "נמי"]
def paragraph13 : List String := ["א\"ל", "תניתוה", "דם", "הנדה", "ובשר", "המת", "מטמאין", "לחים", "ויבשים", "אמר", "ליה", "לח", "ונעשה", "יבש", "לא", "קא", "מיבעיא", "לי", "כי", "מיבעיא", "לי", "יבש", "מעיקרא"]

def words : List String := paragraph12 ++ paragraph13
abbrev settledImpure (wetAtFirst dryNow : Bool) : Bool := wetAtFirst || !dryNow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 3).take 1 = ["יוסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 14).take 6 = ["כי", "יזוב", "זוב", "דמה", "אמר", "רחמנא"]) ∧
    (settledImpure w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 44).take 7 = ["דם", "הנדה", "ובשר", "המת", "מטמאין", "לחים", "ויבשים"]) ∧
    (settledImpure true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DryBloodOfTheMenstruant
