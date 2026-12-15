import VerifiedTalmud.Catalog
/-! 102b:14–15. Check the last two words of the verse as quoted by Rabban Gamliel’s interlocutor. Rabban Gamliel’s reply keeps the verb but contrasts the following prepositions. -/
namespace Talmud.FromThemAndToThemInHosea
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "ההוא", "מינא", "לר\"ג", "עמא", "דחלץ", "ליה", "מריה", "מיניה", "דכתיב", "(הושע", "ה,", "ו)", "בצאנם", "ובבקרם", "ילכו", "לבקש", "את", "ה'", "ולא", "ימצאו", "חלץ", "מהם"]
def paragraph15 : List String := ["אמר", "ליה", "שוטה", "מי", "כתיב", "חלץ", "להם", "חלץ", "מהם", "כתיב", "ואילו", "יבמה", "דחלצו", "לה", "אחין", "מידי", "מששא", "אית", "ביה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev actual := ["חלץ","מהם"]
abbrev hypothetical := ["חלץ","להם"]

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 4).take 1 = ["לר\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 20).take 4 = ["ולא", "ימצאו", "חלץ", "מהם"]) ∧
    (paragraph14.reverse.take 2 = actual.reverse) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 27).take 7 = ["מי", "כתיב", "חלץ", "להם", "חלץ", "מהם", "כתיב"]) ∧
    ((paragraph15.drop 5).take 4 = hypothetical ++ actual ∧ actual.head? = hypothetical.head? ∧ actual.tail ≠ hypothetical.tail) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromThemAndToThemInHosea
