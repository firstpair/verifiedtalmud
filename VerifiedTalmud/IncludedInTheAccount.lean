import VerifiedTalmud.Catalog
/-! 118b:9. Two baraitot disagree. One yes, one no. -/
namespace Talmud.IncludedInTheAccount
open Catalog

def words : List String := ["לימא", "מנין", "פוטר", "תנאי", "היא", "דתניא", "הגוזל", "את", "חבירו", "והבליע", "לו", "בחשבון", "תני", "חדא", "יצא", "ותניא", "אידך", "לא", "יצא"]

abbrev opinions3074 : List Bool := [true,false]

theorem textualCase  :
    ((words.drop 6).take 6 = ["הגוזל", "את", "חבירו", "והבליע", "לו", "בחשבון"]) ∧
    (opinions3074.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["תני", "חדא", "יצא", "ותניא", "אידך", "לא", "יצא"]) ∧
    (opinions3074 = [true,false]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncludedInTheAccount
