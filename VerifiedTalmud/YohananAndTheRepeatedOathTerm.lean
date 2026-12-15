import VerifiedTalmud.Catalog
/-! 21a:8. Count the two standalone tokens of the repeated term in Rabbi Yohanan’s argument. A second allocation to the first category would exhaust the textual resource. The transfer to the false oath is the stated interpretive rule. -/
namespace Talmud.YohananAndTheRepeatedOathTerm
open Catalog

def words : List String := ["אשכחן", "שבועת", "שוא", "שבועת", "שקר", "מנלן", "ר'", "יוחנן", "דידיה", "אמר", "לשוא", "לשוא", "שתי", "פעמים", "אם", "אינו", "ענין", "לשבועת", "שוא", "תנהו", "ענין", "לשבועת", "שקר"]

abbrev spare65 (used : Nat) := words.count "לשוא" - used

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["יוחנן", "דידיה", "אמר", "לשוא", "לשוא", "שתי", "פעמים"]) ∧
    (words.count "לשוא" = 2 ∧ spare65 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 9 = ["אם", "אינו", "ענין", "לשבועת", "שוא", "תנהו", "ענין", "לשבועת", "שקר"]) ∧
    (spare65 2 = 0 ∧ spare65 1 > spare65 2 ∧ words.getLast? = some "שקר") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheRepeatedOathTerm
