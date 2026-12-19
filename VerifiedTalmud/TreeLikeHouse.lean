import VerifiedTalmud.Catalog
/-! 9b:3. Like house. More. -/
namespace Talmud.TreeLikeHouse
open Catalog

def words : List String := ["ממאי", "מדקתני", "כאילו", "עשאה", "בתוך", "הבית", "למה", "לי", "למיתני", "כאילו", "עשאה", "בתוך", "הבית", "ליתני", "פסולה", "אלא", "הא", "קמ\"ל", "דאילן", "דומיא", "דבית", "מה", "בית", "צלתו", "מרובה", "מחמתו", "אף", "אילן", "צלתו", "מרובה", "מחמתו"]

abbrev shade5543 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 3 = ["דאילן", "דומיא", "דבית"]) ∧
    (shade5543 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["אף", "אילן", "צלתו", "מרובה", "מחמתו"]) ∧
    (shade5543 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreeLikeHouse
