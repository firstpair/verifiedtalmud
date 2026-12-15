import VerifiedTalmud.Catalog
/-! 26b:1. Fix the misplaced application in the mishna. The first coordinate records fitness for eating. Assume all other requirements hold and vary only the placement on the altar. -/
namespace Talmud.ShmuelOnMeatAndAtonement
open Catalog

def words : List String := ["גמ׳", "אמר", "שמואל", "פסול", "בשר", "אבל", "בעלים", "נתכפרו", "מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "יז,", "יא)", "ואני", "נתתיו", "לכם", "על", "המזבח", "לכפר", "כיון", "שהגיע", "דם", "למזבח", "נתכפרו", "בעלים"]

abbrev outcome (reached misplaced : Bool) := (reached && !misplaced, reached)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["פסול", "בשר", "אבל", "בעלים", "נתכפרו"]) ∧
    (outcome true true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 6 = ["כיון", "שהגיע", "דם", "למזבח", "נתכפרו", "בעלים"]) ∧
    ((outcome true m).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShmuelOnMeatAndAtonement
