import VerifiedTalmud.Catalog
/-! 107a:7. Creeping. Liable. -/
namespace Talmud.SkinOfCreepingThings
open Catalog

def words : List String := ["ולענין", "שבת", "לא", "פליגי", "והתניא", "הצד", "אחד", "משמנה", "שרצים", "האמורים", "בתורה", "החובל", "בהן", "חייב", "דברי", "ר'", "יוחנן", "בן", "נורי", "וחכמים", "אומרים", "אין", "עור", "אלא"]

abbrev liable5633 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 6 = ["הצד", "אחד", "משמנה", "שרצים", "האמורים", "בתורה"]) ∧
    (liable5633 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["החובל", "בהן", "חייב"]) ∧
    (liable5633 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkinOfCreepingThings
