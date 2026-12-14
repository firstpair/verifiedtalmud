import VerifiedTalmud.Catalog
/-! 49b:6. A true flag denotes permitted fat and a false flag forbidden fat. Compare the two stated rules for the same piece of fat. -/
namespace Talmud.SealingFatDispute
open Catalog

def words : List String := ["אמר", "רב", "חלב", "טהור", "סותם", "טמא", "אינו", "סותם", "ורב", "ששת", "אומר", "אחד", "זה", "ואחד", "זה", "סותם"]

abbrev ravSeals (pure : Bool) := pure
abbrev sheshetSeals (_pure : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חלב"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 1 = ["ששת"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 6 = ["חלב", "טהור", "סותם", "טמא", "אינו", "סותם"]) ∧
    (ravSeals p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 5 = ["אחד", "זה", "ואחד", "זה", "סותם"]) ∧
    (ravSeals p ≠ sheshetSeals p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SealingFatDispute
