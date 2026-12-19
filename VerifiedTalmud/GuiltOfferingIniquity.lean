import VerifiedTalmud.Catalog
/-! 4a:9–10. Iniquity. Not his iniquity. -/
namespace Talmud.GuiltOfferingIniquity
open Catalog

def paragraph9 : List String := ["אלא", "מעתה", "אשם", "יהא", "פסול", "שלא", "לשמו", "דגמר", "עון", "עון", "מחטאת"]
def paragraph10 : List String := ["דנין", "עון", "מעון", "ואין", "דנין", "עונו", "מעון"]

def words : List String := paragraph9 ++ paragraph10
abbrev derived4995 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 4 = ["דגמר", "עון", "עון", "מחטאת"]) ∧
    (derived4995 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["דנין", "עון", "מעון", "ואין", "דנין", "עונו", "מעון"]) ∧
    (derived4995 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltOfferingIniquity
