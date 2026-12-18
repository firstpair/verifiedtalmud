import VerifiedTalmud.Catalog
/-! 105a:6. Value at the start, in perutot. It was worth a peruta at the outset. -/
namespace Talmud.WorthAPerutaAtTheStart
open Catalog

def words : List String := ["טעמא", "דאיתיה", "בעיניה", "הא", "ליתיה", "בעיניה", "אע\"ג", "דהשתא", "לאו", "ממונא", "כיון", "דמעיקרא", "ממונא", "הוא", "בעי", "שלומי", "הכא", "נמי", "אף", "על", "גב", "דהשתא", "לא", "שוה", "פרוטה", "[כיון", "דמעיקרא", "הוי", "שוה", "פרוטה]", "בעי", "שלומי"]

abbrev pays2727 (originalWorth : Nat) : Bool := originalWorth ≥ 1

theorem textualCase  :
    ((words.drop 0).take 3 = ["טעמא", "דאיתיה", "בעיניה"]) ∧
    (pays2727 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 9 = ["הכא", "נמי", "אף", "על", "גב", "דהשתא", "לא", "שוה", "פרוטה"]) ∧
    (pays2727 1 = true ∧ pays2727 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorthAPerutaAtTheStart
