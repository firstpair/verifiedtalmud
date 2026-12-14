import VerifiedTalmud.Catalog
/-! 52a:5–6. The numbers are the rulings learned and the one he doubted. Rav learned four but held three, doubting the fourth, betrothal not given to consummation, since it depends on Abaye or Rava. The first flag says the produce is ownerless Sabbatical produce; the second that it was taken from her. Only because Sabbatical produce is ownerless is she betrothed; in other years it is theft of her property and fails. -/
namespace Talmud.FourRulingsRavHeldThree
open Catalog

def paragraph5 : List String := ["מעשה", "בחמש", "נשים", "אמר", "רב", "ש\"מ", "ממתניתין", "ארבע", "ונקיט", "רב", "בידיה", "תלת"]
def paragraph6 : List String := ["ש\"מ", "המקדש", "בפירות", "שביעית", "מקודשת", "ושמע", "מינה", "קידשה", "בגזל", "אינה", "מקודשת", "אפילו", "בגזל", "דידה", "ממאי", "מדקתני", "שלהם", "היתה", "ושל", "שביעית", "היתה", "טעמא", "דשביעית", "דהפקר", "הוא", "הא", "דשאר", "שני", "שבוע", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev rulingsHeld (learned doubtful : Nat) : Nat := learned - doubtful
abbrev betrothedWithFruit (ownerless stolenFromHer : Bool) : Bool := !stolenFromHer || ownerless

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "ש\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 5).take 7 = ["ש\"מ", "ממתניתין", "ארבע", "ונקיט", "רב", "בידיה", "תלת"]) ∧
    (rulingsHeld 4 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 33).take 4 = ["טעמא", "דשביעית", "דהפקר", "הוא"]) ∧
    (betrothedWithFruit true s = true ∧ betrothedWithFruit false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FourRulingsRavHeldThree
