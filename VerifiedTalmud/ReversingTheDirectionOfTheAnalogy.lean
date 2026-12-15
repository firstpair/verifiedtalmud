import VerifiedTalmud.Catalog
import VerifiedTalmud.WhoSaysYourBloodIsRedder
/-! 73a:5. Track the reverse inference only. Fix an established source rule and vary whether the target was already established independently. Treat the cited juxtaposition as licensed and test dependence on the source proposition. -/
namespace Talmud.ReversingTheDirectionOfTheAnalogy
open Catalog

def words : List String := ["מעתה", "הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "רוצח", "לנערה", "המאורסה", "מה", "נערה", "המאורסה", "ניתן", "להצילה", "בנפשו", "אף", "רוצח", "ניתן", "להצילו", "בנפשו"]

abbrev closure (transfer source target : Bool) := target || (transfer && source)

abbrev parallelWords := (words.drop 1).take 21

theorem textualCase (t r : Bool) :
    ((words.drop 1).take 10 = ["הרי", "זה", "בא", "ללמד", "ונמצא", "למד", "מקיש", "רוצח", "לנערה", "המאורסה"] ∧
     parallelWords = ((Talmud.WhoSaysYourBloodIsRedder.paragraph3).drop 0).take 21) ∧
    (closure t true r ≠ r ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 11).take 11 = ["מה", "נערה", "המאורסה", "ניתן", "להצילה", "בנפשו", "אף", "רוצח", "ניתן", "להצילו", "בנפשו"]) ∧
    (closure true s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReversingTheDirectionOfTheAnalogy
