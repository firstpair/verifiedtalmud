import VerifiedTalmud.Catalog
/-! 33b:14. Represent possible clarification by Elijah as a possibility rather than an asserted event. Assume the contents remain available. The proposed distinction assumes certain loss if left alone. It permits agreement with the Rabbis without proving agreement. -/
namespace Talmud.PossibleClarificationAndCertainLoss
open Catalog

def words : List String := ["וע\"כ", "לא", "קאמר", "רבן", "גמליאל", "התם", "דשמא", "יבא", "אליהו", "ויטהרנה", "אבל", "הכא", "דאי", "שביק", "ליה", "מיית", "כרבנן", "ס\"ל"]

abbrev possiblyUseful (clarifiable lost : Bool) := clarifiable && !lost

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 3).take 2 = ["רבן", "גמליאל"]) else
  if p = «elijah» then decide ((words.drop 8).take 1 = ["אליהו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 1).take 9 = ["לא", "קאמר", "רבן", "גמליאל", "התם", "דשמא", "יבא", "אליהו", "ויטהרנה"]) ∧
    (possiblyUseful c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 10).take 8 = ["אבל", "הכא", "דאי", "שביק", "ליה", "מיית", "כרבנן", "ס\"ל"]) ∧
    (possiblyUseful c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PossibleClarificationAndCertainLoss
