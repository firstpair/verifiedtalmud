import VerifiedTalmud.Catalog
/-! 11a:1. Sitting. Inn to inn. -/
namespace Talmud.SittingInBoat
open Catalog

def words : List String := ["דיתיב", "בארבא", "אי", "נמי", "דקאזיל", "מאוונא", "לאוונא"]

abbrev boat4618 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["דיתיב", "בארבא"]) ∧
    (boat4618 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["דקאזיל", "מאוונא", "לאוונא"]) ∧
    (boat4618 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SittingInBoat
