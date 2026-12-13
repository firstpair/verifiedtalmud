import VerifiedTalmud.Catalog
/-! 65a:6. If this particular cooking allowance recurs unchanged, its excess over one seah a week equals the number of weeks in seahs. Count whole seahs for cooking alone. Covering a given span but falling short of one more week leaves at most one seah unused. -/
namespace Talmud.AbbahuAndTheWeeklyCookingAllowance
open Catalog

def words : List String := ["ואי", "בעית", "אימא", "רגילה", "נותנין", "לה", "לציקי", "קדירה", "דא\"ר", "אבהו", "א\"ר", "יוחנן", "מעשה", "בכלתו", "של", "נקדימון", "בן", "גוריון", "שפסקו", "לה", "חכמים", "סאתים", "יין", "לציקי", "קדרה", "מערב", "שבת", "לע\"ש", "אמרה", "להן", "כך", "תפסקו", "לבנותיכם", "תנא", "שומרת", "יבם", "היתה", "ולא", "ענו", "אחריה", "אמן"]

def allotted (weeks : Nat) := 2 * weeks

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 9).take 1 = ["אבהו"]) else
  if p = «nakdimon» then decide ((words.drop 15).take 3 = ["נקדימון", "בן", "גוריון"]) else
  false

theorem textualCase (weeks : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «nakdimon» = true ∧
     (words.drop 13).take 5 = ["בכלתו", "של", "נקדימון", "בן", "גוריון"] ∧
     (words.drop 21).take 4 = ["סאתים", "יין", "לציקי", "קדרה"] ∧
     (words.drop 25).take 3 = ["מערב", "שבת", "לע\"ש"]) ∧
    (allotted weeks - weeks = weeks) := by
  refine ⟨by decide, ?_⟩
  unfold allotted
  omega

theorem consequence (n s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «nakdimon» = true ∧
     (words.drop 6).take 2 = ["לציקי", "קדירה"] ∧
     (words.drop 18).take 5 = ["שפסקו", "לה", "חכמים", "סאתים", "יין"] ∧
     (words.drop 25).take 3 = ["מערב", "שבת", "לע\"ש"]) ∧
    ((allotted n ≤ s ∧ s < allotted (n+1)) ↔ s = 2*n ∨ s = 2*n+1) := by
  refine ⟨by decide, ?_⟩
  unfold allotted
  omega

end Talmud.AbbahuAndTheWeeklyCookingAllowance
