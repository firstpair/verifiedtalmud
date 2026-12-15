import VerifiedTalmud.Catalog
/-! 51a:24–25. The alignment distinguishes agency from the number of responsible people. Count exegetical uses of the two occurrences. Read Rabbi as Yehuda HaNasi. His stylistic account leaves the second occurrence without a separate function. -/
namespace Talmud.TheSecondManAndPitFormula
open Catalog

def paragraph24 : List String := ["ורבנן", "תרי", "איש", "בור", "כתיבי"]
def paragraph25 : List String := ["ורבי", "איידי", "דכתב", "האי", "כתב", "האי"]

def words : List String := paragraph24 ++ paragraph25
abbrev independent (stylistic : Bool) := if stylistic then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ורבנן", "תרי", "איש", "בור", "כתיבי"]) ∧
    (independent false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 6 = ["ורבי", "איידי", "דכתב", "האי", "כתב", "האי"]) ∧
    (independent s < 2 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheSecondManAndPitFormula
