import VerifiedTalmud.Catalog
/-! 64a:13. The surviving goat of the first pair is not permanently rejected. The corresponding new goat is independently eligible. A compelled choice would require the alternative to be unavailable. Preserve the question about priority. -/
namespace Talmud.EligibilityDoesNotChooseTheGoat
open Catalog

def words : List String := ["ולרב", "נהי", "נמי", "דבעלי", "חיים", "אינן", "נדחין", "אי", "בעי", "האי", "נקריב", "אי", "בעי", "האי", "נקריב"]

abbrev eligible (first rejected : Bool) := !first || !rejected
abbrev compelled (first rejected : Bool) := eligible first rejected && !eligible (!first) rejected

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ולרב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["ולרב", "נהי", "נמי", "דבעלי", "חיים", "אינן", "נדחין"]) ∧
    (eligible f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["אי", "בעי", "האי", "נקריב", "אי", "בעי", "האי", "נקריב"]) ∧
    (compelled f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EligibilityDoesNotChooseTheGoat
