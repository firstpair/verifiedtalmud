import VerifiedTalmud.Catalog
/-! 76a:1–2. The first clause leaves the period unspecified. The second states it expressly. None marks the unresolved question about how to distinguish the clauses on Rav Ashi’s account. -/
namespace Talmud.RavasReadingOfTheTwoClauses
open Catalog

def paragraph1 : List String := ["בשלמא", "לרבא", "רישא", "בדלא", "פריש", "סיפא", "דפריש"]
def paragraph2 : List String := ["אלא", "לרב", "אשי", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "קשיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev explicitPeriod (rava latter : Bool) := if rava then some latter else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 8).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["בשלמא", "לרבא", "רישא", "בדלא", "פריש", "סיפא", "דפריש"]) ∧
    (explicitPeriod true false = some false ∧ explicitPeriod true true = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 10 = ["אלא", "לרב", "אשי", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "קשיא"]) ∧
    (explicitPeriod false c = none ∧ explicitPeriod true c ≠ none) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RavasReadingOfTheTwoClauses
