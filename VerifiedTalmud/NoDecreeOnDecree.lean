import VerifiedTalmud.Catalog
/-! 3a:1. Asked. One decree. -/
namespace Talmud.NoDecreeOnDecree
open Catalog

def words : List String := ["גזרה", "שמא", "יעלה", "ויתלוש", "היא", "גופה", "גזרה", "ואנן", "ניקום", "ונגזור", "גזרה", "לגזרה", "כולה", "חדא", "גזרה", "היא"]

abbrev one5659 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 5 = ["ואנן", "ניקום", "ונגזור", "גזרה", "לגזרה"]) ∧
    (one5659 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["כולה", "חדא", "גזרה", "היא"]) ∧
    (one5659 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDecreeOnDecree
