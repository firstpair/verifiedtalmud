import VerifiedTalmud.Catalog
/-! 101b:10. The flag says whether his own house fell. You are no better than me. -/
namespace Talmud.LandlordsHouseFell
open Catalog

def words : List String := ["פשיטא", "נפל", "ליה", "ביתא", "א\"ל", "לא", "עדיפת", "מינאי"]

abbrev evicts2835 (houseFell : Bool) : Bool := houseFell

theorem textualCase  :
    ((words.drop 0).take 4 = ["פשיטא", "נפל", "ליה", "ביתא"]) ∧
    (evicts2835 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["א\"ל", "לא", "עדיפת", "מינאי"]) ∧
    (evicts2835 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandlordsHouseFell
