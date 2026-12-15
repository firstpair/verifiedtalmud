import VerifiedTalmud.Catalog
/-! 76a:3. Stage 0 is the wheat kernels, 1 the dough; the flag marks Rabbi Yosei’s view. The first tanna puts them on the kernels. The baraita settles the dilemma: Rabbi Yosei says rubbing and striking are done on the dough, not on the kernels. -/
namespace Talmud.RubbingOnTheDough
open Catalog

def words : List String := ["שיפה", "ובעיטה", "בחיטין", "רבי", "יוסי", "אומר", "בבצק:", "איבעיא", "להו", "בבצק", "ולא", "בחיטין", "או", "דלמא", "אף", "בבצק", "תא", "שמע", "דתניא", "שיפה", "ובעיטה", "בחיטין", "רבי", "יוסי", "אומר", "שיפה", "ובעיטה", "בבצק:"]

abbrev doneOn (yoseView : Bool) (stage : Nat) : Bool := if yoseView then decide (stage = 1) else decide (stage = 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["שיפה", "ובעיטה", "בחיטין"]) ∧
    (doneOn false 0 = true ∧ doneOn false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 5 = ["רבי", "יוסי", "אומר", "שיפה", "ובעיטה"]) ∧
    (doneOn true 1 = true ∧ doneOn true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RubbingOnTheDough
