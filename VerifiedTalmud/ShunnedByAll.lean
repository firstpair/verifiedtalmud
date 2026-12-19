import VerifiedTalmud.Catalog
/-! 100b:25. What does it mean? Forbidden to two men. -/
namespace Talmud.ShunnedByAll
open Catalog

def words : List String := ["מאי", "מנודה", "מכל", "אדם", "אילימא", "משום", "דאסיר", "לה", "ייחוד", "איהו", "נמי", "אסיר", "ליה", "ייחוד", "אלא", "דאסירא", "לבי", "תרי"]

abbrev twoMen3639 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מאי", "מנודה", "מכל", "אדם"]) ∧
    (twoMen3639 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["אלא", "דאסירא", "לבי", "תרי"]) ∧
    (twoMen3639 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShunnedByAll
