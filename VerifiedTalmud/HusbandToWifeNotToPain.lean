import VerifiedTalmud.Catalog
/-! 32a:7. Asked. Not to pain. -/
namespace Talmud.HusbandToWifeNotToPain
open Catalog

def words : List String := ["קדם", "הוא", "אצל", "אשתו", "למה", "לי", "מהו", "דתימא", "כי", "לא", "אמרינן", "לצעורה", "קא", "מיכוין", "ה\"מ", "לשליח", "אבל", "לדידה", "ודאי", "לצעורה", "קא", "מיכוין", "קמ\"ל"]

abbrev pain4832 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["קדם", "הוא", "אצל", "אשתו", "למה", "לי"]) ∧
    (pain4832 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["אבל", "לדידה", "ודאי", "לצעורה", "קא", "מיכוין", "קמ\"ל"]) ∧
    (pain4832 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandToWifeNotToPain
