import VerifiedTalmud.Catalog
/-! 62a:8. The flag says whether she deceived him. Betrothed. -/
namespace Talmud.NotDeceivedNotVoid
open Catalog

def words : List String := ["מתני׳", "המקדש", "את", "האשה", "ואמר", "כסבור", "הייתי", "שהיא", "כהנת", "והרי", "היא", "לויה", "לויה", "והרי", "היא", "כהנת", "עניה", "והרי", "היא", "עשירה", "עשירה", "והרי", "היא", "עניה", "הרי", "זו", "מקודשת", "מפני", "שלא", "הטעתו"]

abbrev betrothed3432 (deceived : Bool) : Bool := !deceived

theorem textualCase  :
    ((words.drop 5).take 7 = ["כסבור", "הייתי", "שהיא", "כהנת", "והרי", "היא", "לויה"]) ∧
    (betrothed3432 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["הרי", "זו", "מקודשת", "מפני", "שלא", "הטעתו"]) ∧
    (betrothed3432 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotDeceivedNotVoid
