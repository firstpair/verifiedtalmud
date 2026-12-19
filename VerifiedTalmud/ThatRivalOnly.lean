import VerifiedTalmud.Catalog
/-! 119a:3. Concern. No. -/
namespace Talmud.ThatRivalOnly
open Catalog

def words : List String := ["גמ׳", "מאי", "היא", "צרתה", "הא", "קמ\"ל", "להא", "צרה", "הוא", "דחיישינן", "אבל", "לצרה", "אחריתי", "לא", "חיישינן:"]

abbrev concern5444 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["להא", "צרה", "הוא", "דחיישינן"]) ∧
    (concern5444 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["אבל", "לצרה", "אחריתי", "לא", "חיישינן:"]) ∧
    (concern5444 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThatRivalOnly
