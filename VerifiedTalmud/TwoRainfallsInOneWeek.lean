import VerifiedTalmud.Catalog
/-! 63a:4–5. Rabban Shimon ben Gamliel counts both milestones. The discussion aligns his teaching with Yosei. The first input denotes seven successive days of rain. The answer specifies the plural form until the rains. None leaves other formulations outside this example. -/
namespace Talmud.TwoRainfallsInOneWeek
open Catalog

def paragraph4 : List String := ["ואמרינן", "עלה", "כמאן", "אזלא", "הא", "דתניא", "רשב\"ג", "אומר", "גשמים", "שירדו", "שבעה", "ימים", "זה", "אחר", "זה", "אתה", "מונה", "בהן", "רביעה", "ראשונה", "ושניה", "כמאן", "כרבי", "יוסי"]
def paragraph5 : List String := ["ההוא", "דאמר", "עד", "הגשמים:"]

def words : List String := paragraph4 ++ paragraph5
abbrev counted (continuous plural : Bool) := if continuous && plural then some (true,true) else none

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 7 = ["גשמים", "שירדו", "שבעה", "ימים", "זה", "אחר", "זה"] ∧
     (words.drop 18).take 6 = ["רביעה", "ראשונה", "ושניה", "כמאן", "כרבי", "יוסי"]) ∧
    (counted true true = some (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 4 = ["ההוא", "דאמר", "עד", "הגשמים:"]) ∧
    (counted true p ≠ none ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoRainfallsInOneWeek
