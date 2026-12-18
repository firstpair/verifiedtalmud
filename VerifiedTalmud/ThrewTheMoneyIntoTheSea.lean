import VerifiedTalmud.Catalog
/-! 8b:4. The flag says whether she destroyed it. She says: take it, I do not want it. -/
namespace Talmud.ThrewTheMoneyIntoTheSea
open Catalog

def words : List String := ["ת\"ר", "התקדשי", "לי", "במנה", "נטלתו", "וזרקתו", "לים", "או", "לאור", "או", "לכל", "דבר", "האבד", "אינה", "מקודשת", "הא", "שדיתינהו", "קמיה", "הוו", "קידושין", "הא", "קאמרה", "ליה", "שקיל", "לא", "בעינא"]

abbrev betrothed2864 (destroyed : Bool) : Bool := !destroyed

theorem textualCase  :
    ((words.drop 1).take 6 = ["התקדשי", "לי", "במנה", "נטלתו", "וזרקתו", "לים"]) ∧
    (betrothed2864 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["הא", "קאמרה", "ליה", "שקיל", "לא", "בעינא"]) ∧
    (betrothed2864 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrewTheMoneyIntoTheSea
