import VerifiedTalmud.Catalog
/-! 7a:1. Fix consecration of a blemished animal. Known means the other animal is already designated for the Lord. Include the known destination case as the additional case taught here. -/
namespace Talmud.KnownDestinationAfterTheLottery
open Catalog

def words : List String := ["ס\"ד", "אמינא", "בשלמא", "מעיקרא", "לא", "ידענא", "אי", "האי", "מיקבע", "לשם", "אבל", "הכא", "כיון", "דאינכר", "שם", "לא", "לקי", "קמ\"ל"]

abbrev proposed (known : Bool) := !known
abbrev taught (known : Bool) := proposed known || known

theorem textualCase (k : Bool) :
    ((words.drop 3).take 7 = ["מעיקרא", "לא", "ידענא", "אי", "האי", "מיקבע", "לשם"] ∧
     (words.drop 10).take 7 = ["אבל", "הכא", "כיון", "דאינכר", "שם", "לא", "לקי"]) ∧
    (proposed k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 12).take 6 = ["כיון", "דאינכר", "שם", "לא", "לקי", "קמ\"ל"]) ∧
    (taught k ≠ proposed k ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KnownDestinationAfterTheLottery
