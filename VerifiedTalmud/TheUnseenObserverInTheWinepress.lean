import VerifiedTalmud.Catalog
/-! 70a:9. A person who hid among the barrels could imagine someone else had also hidden there. An unseen observer is possible even without a visible one. The explanation turns on perceived observation. It makes no claim that a second person was actually there. -/
namespace Talmud.TheUnseenObserverInTheWinepress
open Catalog

def words : List String := ["ההוא", "אריא", "דהוה", "נהים", "במעצרתא", "שמע", "עובד", "כוכבים", "טשא", "ביני", "דני", "אמר", "רבא", "חמרא", "שרי", "מימר", "אמר", "כי", "היכי", "דטשינא", "אנא", "איטשא", "נמי", "ישראל", "אחוריי", "וקא", "חזי", "לי"]

abbrev observed126 (visible hiddenPossible : Bool) := visible || hiddenPossible

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["ההוא", "אריא", "דהוה", "נהים", "במעצרתא"] ∧
     (words.drop 8).take 3 = ["טשא", "ביני", "דני"] ∧
     (words.drop 11).take 4 = ["אמר", "רבא", "חמרא", "שרי"]) ∧
    (observed126 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 11 = ["כי", "היכי", "דטשינא", "אנא", "איטשא", "נמי", "ישראל", "אחוריי", "וקא", "חזי", "לי"]) ∧
    (observed126 v false ≠ observed126 v true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheUnseenObserverInTheWinepress
