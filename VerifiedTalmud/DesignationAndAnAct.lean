import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:7. In the teaching recited before Rabbi Yoḥanan, designation alone does not establish the prohibition under discussion. The action condition affects the result only in a designated case. Without a qualifying act the test fails under either assumption about designation. Failure by itself therefore does not show that there was no designation. -/
namespace Talmud.DesignationAndAnAct
open Catalog

def words : List String := ["דתני", "רב", "חנניא", "טריטאה", "קמיה", "דר'", "יוחנן", "אין", "מוקצה", "אסור", "אלא", "עד", "שיעשו", "בו", "מעשה", "הוא", "תני", "לה", "והדר", "אמר", "לה", "מאי", "מעשה", "עד", "שיגזז", "ויעבדו", "בו"]

def supported (designation action : Bool) := designation && action

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hananya-terita» then decide ((words.drop 1).take 3 = ["רב", "חנניא", "טריטאה"]) else
  false

theorem textualCase (d : Bool) :
    (participant «hananya-terita» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["אין", "מוקצה", "אסור", "אלא", "עד", "שיעשו", "בו", "מעשה"] ∧
     (words.drop 21).take 6 = ["מאי", "מעשה", "עד", "שיגזז", "ויעבדו", "בו"]) ∧
    (supported d true ≠ supported d false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (participant «hananya-terita» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 8 = ["אין", "מוקצה", "אסור", "אלא", "עד", "שיעשו", "בו", "מעשה"]) ∧
    (supported d false = false ∧ supported d false = supported (!d) false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DesignationAndAnAct
