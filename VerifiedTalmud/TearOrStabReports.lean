import VerifiedTalmud.Catalog
/-! 85b:14–15. A true value stands for “go and tear” and a false value for “go and stab.” The Gemara asks why each version did not use the other instruction. -/
namespace Talmud.TearOrStabReports
open Catalog

def paragraph14 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "צא", "טרוף", "אמר", "ליה", "כי", "אתא", "רבין", "אמר", "צא", "נחור", "אמר", "ליה"]
def paragraph15 : List String := ["למאן", "דאמר", "צא", "טרוף", "מאי", "טעמא", "לא", "אמר", "צא", "נחור"]

def words : List String := paragraph14 ++ paragraph15
abbrev report (p : Person) : Option Bool := if p = «rav-dimi» then some true else if p = «ravin» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «ravin» then decide ((words.drop 11).take 1 = ["רבין"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 0).take 7 = ["כי", "אתא", "רב", "דימי", "אמר", "צא", "טרוף"]) ∧
    (report «rav-dimi» = some true ∧ report «ravin» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 17).take 10 = ["למאן", "דאמר", "צא", "טרוף", "מאי", "טעמא", "לא", "אמר", "צא", "נחור"]) ∧
    (report «rav-dimi» ≠ report «ravin») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TearOrStabReports
