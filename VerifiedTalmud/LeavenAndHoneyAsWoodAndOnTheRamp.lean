import VerifiedTalmud.Catalog
/-! 77a:9–10. The first flag says the view is Rabbi Eliezer’s, the second that the substance is leaven or honey. For the Rabbis “them” limits the permission to burn as wood to leaven and honey; any other substance unfit for the altar may not be brought up even as wood. Rabbi Eliezer does not take this limit from the word, so his flag leaves the permission open. The first flag says the substance is leaven or honey, the second that it was brought up the ramp. Rabbi Eliezer reads “them” as making the ramp like the altar for leaven and honey only; for other substances bringing them onto the ramp is not like offering them. -/
namespace Talmud.LeavenAndHoneyAsWoodAndOnTheRamp
open Catalog

def paragraph9 : List String := ["ורבנן", "מיעט", "רחמנא", "אותם", "אותם", "הוא", "דאי", "אתה", "מעלה", "אבל", "אתה", "מעלה", "לשם", "עצים", "אבל", "מידי", "אחרינא", "לא"]
def paragraph10 : List String := ["ורבי", "אליעזר", "אותם", "הוא", "דרבאי", "לך", "כבש", "כמזבח", "אבל", "מידי", "אחריני", "לא"]

def words : List String := paragraph9 ++ paragraph10
abbrev asWood (eliezer leavenHoney : Bool) : Bool := leavenHoney || eliezer
abbrev rampCounts (leavenHoney onRamp : Bool) : Bool := leavenHoney && onRamp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 4 = ["אבל", "מידי", "אחרינא", "לא"]) ∧
    (asWood false x = x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 6 = ["אותם", "הוא", "דרבאי", "לך", "כבש", "כמזבח"]) ∧
    (rampCounts false r = false ∧ rampCounts true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LeavenAndHoneyAsWoodAndOnTheRamp
