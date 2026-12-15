import VerifiedTalmud.Catalog
/-! 16a:17. He intended piggul at the first, second and third sprinkling; the number counts the sprinklings with that intent, and the flag says each follows the first intent. If every act followed the first intent, repeating piggul at the second and third would be needless. -/
namespace Talmud.PiggulAtEverySprinkling
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אשי", "מידי", "שתק", "קתני", "אלא", "אמר", "רב", "אשי", "הכא", "במאי", "עסקי'", "כגון", "שפיגל", "בראשונה", "ובשניה", "ובשלישית", "דאמרי'", "אי", "ס\"ד", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה", "מיהדר", "פגולי", "בשניה", "(ובשלישית)", "למה", "לי"]

abbrev repeatNeeded (followsFirst : Bool) (rounds : Nat) : Bool := !followsFirst && decide (rounds > 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 14).take 5 = ["כגון", "שפיגל", "בראשונה", "ובשניה", "ובשלישית"]) ∧
    (repeatNeeded false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 22).take 7 = ["כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]) ∧
    (repeatNeeded true 3 = false ∧ repeatNeeded false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulAtEverySprinkling
