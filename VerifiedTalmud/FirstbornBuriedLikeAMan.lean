import VerifiedTalmud.Catalog
/-! 12b:20. Buried like a woman’s firstborn; the flag says whether the person is a firstborn. Everyone does, so the answer is challenged. -/
namespace Talmud.FirstbornBuriedLikeAMan
open Catalog

def words : List String := ["לא", "יקבר", "כבכור", "אדם", "אלא", "אדם", "בכור", "הוא", "דבעי", "קבורה", "פשוט", "לא", "בעי", "קבורה"]

abbrev buried2623 (firstborn : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["לא", "יקבר", "כבכור", "אדם"]) ∧
    (buried2623 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 10 = ["אלא", "אדם", "בכור", "הוא", "דבעי", "קבורה", "פשוט", "לא", "בעי", "קבורה"]) ∧
    (buried2623 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornBuriedLikeAMan
