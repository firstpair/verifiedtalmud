import VerifiedTalmud.Catalog
/-! 108a:10–11. Use the aligned edition’s expansion of the abbreviated mishna. Assume the prior touch transmits impurity. Compare the two initial states under the same contact condition to isolate the Rabbis’ objection. Leave the later reply open. -/
namespace Talmud.TheRabbisContactObjectionToYosei
open Catalog

def paragraph10 : List String := ["טמא", "שאכל", "בין", "קודש", "כו':"]
def paragraph11 : List String := ["שפיר", "קאמרי", "ליה", "רבנן", "לרבי", "יוסי", "הגלילי"]

def words : List String := paragraph10 ++ paragraph11
abbrev pureAtEating (initiallyPure contact : Bool) := initiallyPure && !contact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 9).take 3 = ["לרבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 5 = ["טמא", "שאכל", "בין", "קודש", "כו':"]) ∧
    (pureAtEating p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 5).take 7 = ["שפיר", "קאמרי", "ליה", "רבנן", "לרבי", "יוסי", "הגלילי"]) ∧
    (pureAtEating true t = pureAtEating false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheRabbisContactObjectionToYosei
