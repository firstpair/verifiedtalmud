import VerifiedTalmud.Catalog
/-! 3a:15. Both glosses specify stone. The first explicitly negates dressing and the second affirms it. The shorter two-word glosses identify the smaller and larger brick categories in succession. -/
namespace Talmud.StoneAndBrickVocabularyForTheWall
open Catalog

def words : List String := ["מקום", "שנהגו", "לבנות", "כו':", "גויל", "אבני", "דלא", "משפיא", "גזית", "אבני", "דמשפיא", "דכתיב", "(מלכים", "א", "ז,", "ט)", "כל", "אלה", "אבנים", "יקרות", "כמדות", "גזית", "(וגו')", "כפיסין", "ארחי", "לבינין", "ליבני"]

abbrev rough151 := (words.drop 4).take 4
abbrev smooth151 := (words.drop 8).take 3
abbrev bricks151 := words.drop (words.length - 4)

theorem textualCase  :
    ((words.drop 4).take 4 = ["גויל", "אבני", "דלא", "משפיא"] ∧
     (words.drop 8).take 3 = ["גזית", "אבני", "דמשפיא"]) ∧
    (rough151.drop 1 = ["אבני","דלא","משפיא"] ∧ smooth151.drop 1 = ["אבני","דמשפיא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 4 = ["כפיסין", "ארחי", "לבינין", "ליבני"]) ∧
    (bricks151.take 2 = ["כפיסין","ארחי"] ∧ bricks151.drop 2 = ["לבינין","ליבני"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoneAndBrickVocabularyForTheWall
