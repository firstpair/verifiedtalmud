import VerifiedTalmud.Catalog
/-! 33a:1. One for a bird, two for an animal. A mitzva. -/
namespace Talmud.MostOfOneForBird
open Catalog

def words : List String := ["לכך", "שנינו", "רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה", "וכי", "מאחר", "דאפילו", "פסולא", "מדרבנן", "ליכא", "למה", "לי", "למרק", "מצוה", "למרק"]

abbrev mitzva3964 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["רוב", "אחד", "בעוף", "ורוב", "שנים", "בבהמה"]) ∧
    (mitzva3964 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 2 = ["מצוה", "למרק"]) ∧
    (mitzva3964 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MostOfOneForBird
