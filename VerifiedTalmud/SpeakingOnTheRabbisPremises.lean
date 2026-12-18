import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3b:1. Keep Ravina unnumbered. His instruction leaves the ordering of the opinions intact. Treat a borrowed premise as leaving the speaker’s own position unspecified for either content of the reply. -/
namespace Talmud.SpeakingOnTheRabbisPremises
open Catalog

def words : List String := ["רבינא", "אמר", "לעולם", "לא", "תיפוך", "ורבי", "יהודה", "לדבריהם", "דרבנן", "קאמר", "להו"]

abbrev order := (words.drop 3).take 2
abbrev ownPosition (reply borrowed : Bool) : Option Bool := if borrowed then none else some reply

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ורבי", "יהודה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "אמר", "לעולם"]) else
  false

theorem textualCase  :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["רבינא", "אמר", "לעולם", "לא", "תיפוך"]) ∧
    (order = ["לא","תיפוך"])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 6 = ["ורבי", "יהודה", "לדבריהם", "דרבנן", "קאמר", "להו"]) ∧
    (ownPosition r true = none ∧ ownPosition r false = some r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpeakingOnTheRabbisPremises
