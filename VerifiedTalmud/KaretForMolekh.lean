import VerifiedTalmud.Catalog
/-! 64b:19–20. For passing irregularly. Asked. -/
namespace Talmud.KaretForMolekh
open Catalog

def paragraph19 : List String := ["ולמאן", "דאמר", "מולך", "ע\"ז", "היא", "כרת", "במולך", "למה", "לי", "למעביר", "בנו", "שלא", "כדרכה"]
def paragraph20 : List String := ["ולמאן", "דאמר", "מגדף", "ע\"ז", "היא", "כרת", "במגדף", "למה", "לי"]

def words : List String := paragraph19 ++ paragraph20
abbrev needed3832 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 4 = ["כרת", "במולך", "למה", "לי"]) ∧
    (needed3832 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["כרת", "במגדף", "למה", "לי"]) ∧
    (needed3832 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KaretForMolekh
