import VerifiedTalmud.Catalog
/-! 90a:1. The flag says whether they sweeten the pot. They do not join. -/
namespace Talmud.SweetSpicesJoin
open Catalog

def words : List String := ["במיני", "מתיקה", "שנו", "הואיל", "וראויין", "למתק", "קדירה", "טעמא", "דחזו", "למתק", "את", "הקדירה", "הא", "לאו", "הכי", "לא", "הכא", "נמי", "חזו", "למתק:"]

abbrev join3110 (sweeten : Bool) : Bool := sweeten

theorem textualCase  :
    ((words.drop 0).take 7 = ["במיני", "מתיקה", "שנו", "הואיל", "וראויין", "למתק", "קדירה"]) ∧
    (join3110 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["הא", "לאו", "הכי", "לא"]) ∧
    (join3110 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SweetSpicesJoin
