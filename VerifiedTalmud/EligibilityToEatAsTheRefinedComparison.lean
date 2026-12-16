import VerifiedTalmud.Catalog
/-! 9a:1–3. The original criterion accepts both priest-only offerings and those available also to ordinary Israelites. For the candidates edible by priests, the added requirement of access for non-priests separates peace offerings from sin and guilt offerings. -/
namespace Talmud.EligibilityToEatAsTheRefinedComparison
open Catalog

def paragraph1 : List String := ["דוחין", "קדשים", "הנאכלים", "אצל", "קדשים", "הנאכלין", "ואין", "דוחין", "קדשים", "הנאכלין", "אצל", "קדשים", "שאינן", "נאכלין"]
def paragraph2 : List String := ["אטו", "חטאת", "ואשם", "מי", "לא", "מיתאכלי"]
def paragraph3 : List String := ["אלא", "דוחין", "קדשים", "הנאכלין", "לכל", "אדם", "אצל", "קדשים", "הנאכלין", "לכל", "אדם", "ואין", "דוחין", "קדשים", "הנאכלין", "לכל", "אדם", "אצל", "קדשים", "שאין", "נאכלין", "לכל", "אדם"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev broad139 (priest lay : Bool) := priest || lay
abbrev shared139 (priest lay : Bool) := priest && lay

theorem textualCase  :
    ((words.drop 0).take 6 = ["דוחין", "קדשים", "הנאכלים", "אצל", "קדשים", "הנאכלין"] ∧
     (words.drop 14).take 6 = ["אטו", "חטאת", "ואשם", "מי", "לא", "מיתאכלי"]) ∧
    (broad139 true false = true ∧ broad139 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 21).take 10 = ["דוחין", "קדשים", "הנאכלין", "לכל", "אדם", "אצל", "קדשים", "הנאכלין", "לכל", "אדם"]) ∧
    ((broad139 true l && !shared139 true l) = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.EligibilityToEatAsTheRefinedComparison
