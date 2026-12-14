import VerifiedTalmud.Catalog
/-! 50b:4–5. Use the passage’s comparative step as an explicit premise. The first two predicates concern repeating a juxtaposition or a verbal analogy. The other two concern teaching by a fortiori inference. Exhibit two extensions of the same four facts differing on whether a paradigm can be used. The comparative step makes no assertion about this fifth predicate. -/
namespace Talmud.AnalogyOpenParadigm
open Catalog

def paragraph4 : List String := ["אלא", "קל", "וחומר", "ומה", "היקש", "שאין", "מלמד", "בהיקש", "אי", "מדרבא", "אי", "מדרבינא", "מלמד", "בק\"ו", "מדתנא", "דבי", "רבי", "ישמעאל", "גזירה", "שוה", "המלמדת", "בגז\"ש", "חבירתה", "מדרמי", "בר", "חמא", "אינו", "דין", "שתלמד", "בק\"ו"]
def paragraph5 : List String := ["דבר", "הלמד", "בגז\"ש", "מהו", "שילמד", "בבנין", "אב", "תיקו."]

def words : List String := paragraph4 ++ paragraph5
def premises (jRepeats vRepeats jFort vFort : Prop) := ¬jRepeats ∧ vRepeats ∧ jFort ∧ ((¬jRepeats ∧ vRepeats ∧ jFort) → vFort)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["מדרבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 11).take 1 = ["מדרבינא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 1 = ["ישמעאל"]) else
  if p = «rami-b-hama» then decide ((words.drop 23).take 1 = ["מדרמי"]) else
  false

theorem textualCase (j v a b : Prop) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 3).take 5 = ["ומה", "היקש", "שאין", "מלמד", "בהיקש"] ∧
     (words.drop 18).take 5 = ["גזירה", "שוה", "המלמדת", "בגז\"ש", "חבירתה"]) ∧
    (premises j v a b → b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨hj,hv,ha,step⟩
  exact step ⟨hj,hv,ha⟩

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 30).take 8 = ["דבר", "הלמד", "בגז\"ש", "מהו", "שילמד", "בבנין", "אב", "תיקו."]) ∧
    (∀ p : Bool, ∃ answer : Bool, premises False True True True ∧ answer = p) := by
  refine ⟨by decide, ?_⟩
  intro p
  exact ⟨p, ⟨id, trivial, trivial, fun _ => trivial⟩, rfl⟩

end Talmud.AnalogyOpenParadigm
