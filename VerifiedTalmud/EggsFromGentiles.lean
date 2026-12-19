import VerifiedTalmud.Catalog
/-! 63b:13. Everywhere. None. -/
namespace Talmud.EggsFromGentiles
open Catalog

def words : List String := ["ת\"ר", "לוקחין", "ביצים", "מן", "העובדי", "כוכבים", "בכל", "מקום", "ואין", "חוששין", "לא", "משום", "נבלות", "ולא", "משום", "טרפות"]

abbrev buy3714 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["לוקחין", "ביצים", "מן", "העובדי", "כוכבים", "בכל", "מקום"]) ∧
    (buy3714 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["ואין", "חוששין", "לא", "משום", "נבלות", "ולא", "משום", "טרפות"]) ∧
    (buy3714 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggsFromGentiles
