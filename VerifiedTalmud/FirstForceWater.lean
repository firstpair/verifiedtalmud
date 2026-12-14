import VerifiedTalmud.Catalog
/-! 77b:15. The flags record that he bound the victim and that the water reached him by the first force. Rav Pappa calls this mere indirect causation. -/
namespace Talmud.FirstForceWater
open Catalog

def words : List String := ["אמר", "רב", "פפא", "האי", "מאן", "דכפתיה", "לחבריה", "ואשקיל", "עליה", "בידקא", "דמיא", "גירי", "דידיה", "הוא", "ומיחייב", "הני", "מילי", "בכח", "ראשון", "אבל", "בכח", "שני", "גרמא", "בעלמא", "הוא"]

abbrev liable (bound firstForce : Bool) := bound && firstForce

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 15).take 4 = ["הני", "מילי", "בכח", "ראשון"]) ∧
    (liable true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 19).take 6 = ["אבל", "בכח", "שני", "גרמא", "בעלמא", "הוא"]) ∧
    (liable b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstForceWater
