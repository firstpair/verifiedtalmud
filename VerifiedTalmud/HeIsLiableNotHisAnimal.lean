import VerifiedTalmud.Catalog
/-! 154b:1. The flag says whether only his animal worked. He is liable, not his animal. -/
namespace Talmud.HeIsLiableNotHisAnimal
open Catalog

def words : List String := ["ואפי'", "למ\"ד", "לוקין", "ליכתוב", "רחמנא", "לא", "תעשה", "כל", "מלאכה", "ובהמתך", "אתה", "למה", "לי", "הוא", "ניהו", "דמיחייב", "בהמתו", "לא", "מיחייב:"]

abbrev flogged3258 (animal : Bool) : Bool := !animal

theorem textualCase  :
    ((words.drop 3).take 6 = ["ליכתוב", "רחמנא", "לא", "תעשה", "כל", "מלאכה"]) ∧
    (flogged3258 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["הוא", "ניהו", "דמיחייב", "בהמתו", "לא", "מיחייב:"]) ∧
    (flogged3258 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeIsLiableNotHisAnimal
