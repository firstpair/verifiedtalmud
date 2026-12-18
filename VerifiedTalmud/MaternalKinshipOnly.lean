import VerifiedTalmud.Catalog
/-! 98a:12. The flag says whether the relation is maternal. Maternal: divorce; paternal: keep. -/
namespace Talmud.MaternalKinshipOnly
open Catalog

def words : List String := ["ת\"ש", "גר", "שהיה", "לידתו", "בקדושה", "והורתו", "שלא", "בקדושה", "יש", "לו", "שאר", "האם", "ואין", "לו", "שאר", "האב", "כיצד", "נשא", "אחותו", "מן", "האם", "יוציא", "מן", "האב", "יקיים", "אחות", "האב", "מן", "האם", "יוציא"]

abbrev divorce3121 (maternal : Bool) : Bool := maternal

theorem textualCase  :
    ((words.drop 8).take 8 = ["יש", "לו", "שאר", "האם", "ואין", "לו", "שאר", "האב"]) ∧
    (divorce3121 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["נשא", "אחותו", "מן", "האם", "יוציא", "מן", "האב", "יקיים"]) ∧
    (divorce3121 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaternalKinshipOnly
