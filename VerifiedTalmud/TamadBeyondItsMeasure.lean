import VerifiedTalmud.Catalog
/-! 97a:1. The flags say whether one follows Rabbi Yehuda and whether there is more than the water. All agree it is tithed. -/
namespace Talmud.TamadBeyondItsMeasure
open Catalog

def words : List String := ["המתמד", "ונתן", "מים", "במדה", "ומצא", "כדי", "מדתו", "פטור", "ור'", "יהודה", "מחייב", "עד", "כאן", "לא", "פליגי", "אלא", "בכדי", "מדתו", "אבל", "ביותר", "מכדי", "מדתו", "לא", "פליגי"]

abbrev tithe3061 (yehuda beyond : Bool) : Bool := yehuda || beyond

theorem textualCase  :
    ((words.drop 0).take 11 = ["המתמד", "ונתן", "מים", "במדה", "ומצא", "כדי", "מדתו", "פטור", "ור'", "יהודה", "מחייב"]) ∧
    (tithe3061 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["אבל", "ביותר", "מכדי", "מדתו", "לא", "פליגי"]) ∧
    (tithe3061 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TamadBeyondItsMeasure
