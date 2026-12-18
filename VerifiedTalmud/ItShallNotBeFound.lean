import VerifiedTalmud.Catalog
/-! 6a:1. The flag says whether loss-causing objects count as money. It is in his possession. -/
namespace Talmud.ItShallNotBeFound
open Catalog

def words : List String := ["היינו", "דאיצטריך", "לא", "ימצא", "אלא", "למאן", "דאמר", "כממון", "דמי", "לא", "ימצא", "למה", "לי", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "וכי", "איתיה", "הדר", "בעיניה", "לאו", "ברשותיה", "קאי", "קמשמע", "לן"]

abbrev possessed3227 (likeMoney : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["היינו", "דאיצטריך", "לא", "ימצא"]) ∧
    (possessed3227 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 10 = ["הואיל", "וכי", "איתיה", "הדר", "בעיניה", "לאו", "ברשותיה", "קאי", "קמשמע", "לן"]) ∧
    (possessed3227 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItShallNotBeFound
