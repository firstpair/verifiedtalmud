import VerifiedTalmud.Catalog
/-! 10b:7. Index the subjects of the two openings in order. The pair records the hostile king and the object of hostility in the cited juxtaposition. -/
namespace Talmud.SamuelAndDavidInTheDistressExamples
open Catalog

def words : List String := ["ויהי", "(כי)", "זקן", "שמואל", "ולא", "הלכו", "בניו", "בדרכיו", "(שמואל", "א", "ח,", "ג)", "ויהי", "דוד", "לכל", "דרכיו", "משכיל", "[וה'", "עמו]", "(שמואל", "א", "יח,", "יד)", "ויהי", "שאול", "עוין", "את", "דוד", "(שמואל", "א", "יח,", "ט)", "ויהי", "כי", "ישב", "המלך", "בביתו", "(שמואל", "ב", "ז,", "א)", "רק", "אתה", "לא", "תבנה", "הבית", "(מלכים", "א", "ח", "יט)"]

abbrev subjects := [«samuel-(prophet)»,«king-david»]
abbrev hostility := («king-saul»,«king-david»)

def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  if p = «king-david» then decide ((words.drop 13).take 1 = ["דוד"]) else
  if p = «king-saul» then decide ((words.drop 24).take 1 = ["שאול"]) else
  false

theorem textualCase  :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 2).take 6 = ["זקן", "שמואל", "ולא", "הלכו", "בניו", "בדרכיו"] ∧
     (words.drop 12).take 5 = ["ויהי", "דוד", "לכל", "דרכיו", "משכיל"]) ∧
    (subjects.head? = some «samuel-(prophet)» ∧ subjects.getLast? = some «king-david» ∧ «samuel-(prophet)» ≠ «king-david») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «samuel-(prophet)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 12).take 5 = ["ויהי", "דוד", "לכל", "דרכיו", "משכיל"] ∧
     (words.drop 23).take 5 = ["ויהי", "שאול", "עוין", "את", "דוד"]) ∧
    (hostility.1 = «king-saul» ∧ some hostility.2 = subjects.getLast? ∧ «king-saul» ≠ «king-david») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SamuelAndDavidInTheDistressExamples
