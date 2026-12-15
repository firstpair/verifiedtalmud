import VerifiedTalmud.Catalog
/-! 42b:8. The pair records Abaye and the biblical Eleazar. The first test takes the name to require a man for the stages under discussion. If the same reasoning requires priesthood, a male non-priest is also excluded. The flag tests that extra premise of the objection. -/
namespace Talmud.AbayeTestsTheEleazarInference
open Catalog

def words : List String := ["אמר", "אביי", "היינו", "תיובתיה", "אשה", "מאי", "טעמא", "אלעזר", "ולא", "אשה", "זר", "נמי", "אלעזר", "ולא", "זר"]

abbrev argument : Person × Person := («abaye»,«elazar»)
abbrev excluded (testMale testPriest male priest : Bool) := (testMale && !male) || (testPriest && !priest)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «elazar» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 0).take 4 = ["אמר", "אביי", "היינו", "תיובתיה"] ∧
     (words.drop 7).take 3 = ["אלעזר", "ולא", "אשה"]) ∧
    (argument = («abaye»,«elazar») ∧ excluded true false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 10).take 5 = ["זר", "נמי", "אלעזר", "ולא", "זר"]) ∧
    (excluded true t true false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AbayeTestsTheEleazarInference
