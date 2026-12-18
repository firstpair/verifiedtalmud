import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 90b:8–9. The explanation removes the original betrothal. This tracks only its standing under the proposed annulment, leaving the document’s validity separate. The reply reclassifies the relations so they do not constitute betrothal. Both routes then give the same result. The questioner is called Ravina without a distinguishing patronymic. -/
namespace Talmud.AshiAndTheBasisOfBetrothal
open Catalog

def paragraph8 : List String := ["והא", "הכא", "דמדאורייתא", "בטל", "גט", "ומשום", "מה", "כח", "בית", "דין", "קא", "שרינן", "אשת", "איש", "לעלמא", "מאן", "דמקדש", "אדעתא", "דרבנן", "מקדש", "ואפקעינהו", "רבנן", "לקידושין"]
def paragraph9 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "התינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר", "שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]

def words : List String := paragraph8 ++ paragraph9
inductive Basis where | money | relations deriving DecidableEq
abbrev remains (basis : Basis) (withdrawn : Bool) := match basis with | .money => !withdrawn | .relations => !withdrawn

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 25).take 2 = ["לרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((paragraph9.drop 1).take 3 = ["רבינא", "לרב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 15).take 8 = ["מאן", "דמקדש", "אדעתא", "דרבנן", "מקדש", "ואפקעינהו", "רבנן", "לקידושין"]) ∧
    (remains .money w = false ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 27).take 8 = ["התינח", "דקדיש", "בכספא", "קדיש", "בביאה", "מאי", "איכא", "למימר"] ∧
     (words.drop 35).take 5 = ["שויוה", "רבנן", "לבעילתו", "בעילת", "זנות"]) ∧
    (remains .relations true = false ∧ remains .relations true = remains .money true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiAndTheBasisOfBetrothal
