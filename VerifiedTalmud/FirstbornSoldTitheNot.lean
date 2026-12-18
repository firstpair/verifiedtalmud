import VerifiedTalmud.Catalog
/-! 32a:7. The flag says whether it is a firstborn. Not sold. -/
namespace Talmud.FirstbornSoldTitheNot
open Catalog

def words : List String := ["גופא", "בבכור", "הוא", "אומר", "לא", "יפדה", "ונמכר", "במעשר", "נאמר", "לא", "יגאל", "ואינו", "נמכר", "לא", "חי", "ולא", "שחוט", "ולא", "תם", "ולא", "בעל", "מום", "מנא", "הני", "מילי"]

abbrev maySell3410 (firstborn : Bool) : Bool := firstborn

theorem textualCase  :
    ((words.drop 1).take 6 = ["בבכור", "הוא", "אומר", "לא", "יפדה", "ונמכר"]) ∧
    (maySell3410 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["במעשר", "נאמר", "לא", "יגאל", "ואינו", "נמכר"]) ∧
    (maySell3410 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornSoldTitheNot
