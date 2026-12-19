import VerifiedTalmud.Catalog
/-! 21b:8. At separation. At separation. -/
namespace Talmud.EvenAtSeparation
open Catalog

def words : List String := ["מהו", "דתימא", "מאי", "בשעת", "הפרשה", "דקאמר", "שמואל", "אף", "בשעת", "הפרשה", "ואע\"ג", "דהך", "קמייתא", "תיובתיה", "קמ\"ל:"]

abbrev atSeparation4633 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["דקאמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["מאי", "בשעת", "הפרשה", "דקאמר", "שמואל"]) ∧
    (atSeparation4633 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 3 = ["אף", "בשעת", "הפרשה"]) ∧
    (atSeparation4633 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenAtSeparation
