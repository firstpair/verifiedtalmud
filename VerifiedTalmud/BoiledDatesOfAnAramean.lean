import VerifiedTalmud.Catalog
/-! 38b:14. Kind 0 is sweet dates, edible raw; kind 2 is bitter dates, edible only once cooked; kind 1 is the middling. The flag applies Levi’s prohibition. The sage who is asked answers that his teacher forbade them, and the Gemara names the teacher as Levi, taken as Levi ben Sisi. The one asked, written Rabbi Asi, is not linked because the catalog has more than one Asi of that name. -/
namespace Talmud.BoiledDatesOfAnAramean
open Catalog

def words : List String := ["בעו", "מיניה", "מרבי", "אסי", "הני", "אהיני", "שליקי", "דארמאי", "מאי", "חוליי", "לא", "תיבעי", "לך", "דודאי", "שרו", "מרירי", "לא", "תיבעי", "לך", "דודאי", "אסירי", "כי", "תיבעי", "לך", "מציעאי", "מאי", "אמר", "להו", "מאי", "תיבעי", "להו", "דרבי", "אסר", "ומנו", "לוי"]

abbrev permittedDates (kind : Nat) (leviRule : Bool) : Bool := if kind = 0 then true else if kind = 2 then false else !leviRule

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 34).take 1 = ["לוי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 9).take 12 = ["חוליי", "לא", "תיבעי", "לך", "דודאי", "שרו", "מרירי", "לא", "תיבעי", "לך", "דודאי", "אסירי"]) ∧
    (permittedDates 0 r = true ∧ permittedDates 2 r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 21).take 5 = ["כי", "תיבעי", "לך", "מציעאי", "מאי"] ∧
     (words.drop 31).take 4 = ["דרבי", "אסר", "ומנו", "לוי"]) ∧
    (permittedDates 1 true = false ∧ permittedDates 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoiledDatesOfAnAramean
