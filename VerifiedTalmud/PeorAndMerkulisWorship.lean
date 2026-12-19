import VerifiedTalmud.Catalog
/-! 60b:3. Its worship. Its worship. -/
namespace Talmud.PeorAndMerkulisWorship
open Catalog

def words : List String := ["הפוער", "עצמו", "לבעל", "פעור", "זו", "היא", "עבודתה", "הזורק", "אבן", "למרקוליס", "זו", "היא", "עבודתה:"]

abbrev worship4988 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["הפוער", "עצמו", "לבעל", "פעור", "זו", "היא", "עבודתה"]) ∧
    (worship4988 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["הזורק", "אבן", "למרקוליס", "זו", "היא", "עבודתה:"]) ∧
    (worship4988 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeorAndMerkulisWorship
