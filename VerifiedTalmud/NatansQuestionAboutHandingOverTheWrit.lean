import VerifiedTalmud.Catalog
/-! 63a:16–17. Compare the alternatives posed about Natan without resolving them. Assume a completed handover and distinguish a recipient appointed by the wife. For ordinary delivery before it reaches the wife the husband may still retract. Receipt by her designated agent completes the transfer. -/
namespace Talmud.NatansQuestionAboutHandingOverTheWrit
open Catalog

def paragraph16 : List String := ["איבעיא", "להו", "הילך", "לר'", "נתן", "כזכי", "דמי", "או", "לאו", "כזכי", "דמי"]
def paragraph17 : List String := ["ת\"ש", "האומר", "התקבל", "גט", "זה", "לאשתי", "או", "הולך", "גט", "זה", "לאשתי", "רצה", "לחזור", "יחזור", "האשה", "שאמרה", "התקבל", "לי", "גיטי", "רצה", "לחזור", "לא", "יחזור"]

def words : List String := paragraph16 ++ paragraph17
abbrev authority := «rabbi-natan-habavli»
abbrev retract (wifeAppointed acquired : Bool) := !wifeAppointed && !acquired

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 3).take 2 = ["לר'", "נתן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 0).take 11 = ["איבעיא", "להו", "הילך", "לר'", "נתן", "כזכי", "דמי", "או", "לאו", "כזכי", "דמי"]) ∧
    (authority = «rabbi-natan-habavli» ∧ (retract w true ≠ retract w false ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 22).take 3 = ["רצה", "לחזור", "יחזור"] ∧
     (words.drop 25).take 9 = ["האשה", "שאמרה", "התקבל", "לי", "גיטי", "רצה", "לחזור", "לא", "יחזור"]) ∧
    (retract false false = true ∧ retract true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NatansQuestionAboutHandingOverTheWrit
