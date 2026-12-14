import VerifiedTalmud.Catalog
/-! 82b:5–7. This is the first of the two explanations Abaye puts to Rav Yosef. The case was taught to show how far the Rabbis go. -/
namespace Talmud.SumkhosTwoOlives
open Catalog

def paragraph5 : List String := ["שחטה", "ואת", "בת", "בתה", "[וכו']:", "א\"ל", "אביי", "לרב", "יוסף", "מאי", "טעמא", "דסומכוס"]
def paragraph6 : List String := ["קא", "סבר", "סומכוס", "אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "חייב", "שתי", "חטאות"]
def paragraph7 : List String := ["ובדין", "הוא", "דלישמעינן", "בעלמא", "והאי", "דקא", "משמע", "לן", "בהא", "להודיעך", "כחן", "דרבנן", "דאע\"ג", "דגופין", "מוחלקין", "פטרי", "רבנן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev offerings (sumkhosView : Bool) (olives : Nat) : Nat := if sumkhosView then olives else 1
abbrev liableTwice (sumkhosView separateBodies : Bool) := sumkhosView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["לרב", "יוסף"]) else
  if p = «sumkhos» then decide ((words.drop 11).take 1 = ["דסומכוס"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 15).take 9 = ["אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "חייב", "שתי", "חטאות"]) ∧
    (offerings true 2 = 2 ∧ offerings false 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 33).take 3 = ["להודיעך", "כחן", "דרבנן"]) ∧
    (liableTwice false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SumkhosTwoOlives
