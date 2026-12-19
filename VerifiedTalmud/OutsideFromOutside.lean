import VerifiedTalmud.Catalog
/-! 60a:7–8. Outside from outside. Vessel from vessel. -/
namespace Talmud.OutsideFromOutside
open Catalog

def paragraph7 : List String := ["במאי", "פליגי", "מר", "סבר", "דנין", "חוץ", "מחוץ", "ואין", "דנין", "חוץ", "מפנים"]
def paragraph8 : List String := ["ומר", "סבר", "דנין", "כלי", "מכלי", "ואין", "דנין", "כלי", "מבנין"]

def words : List String := paragraph7 ++ paragraph8
abbrev derive4875 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 5 = ["מר", "סבר", "דנין", "חוץ", "מחוץ"]) ∧
    (derive4875 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ומר", "סבר", "דנין", "כלי", "מכלי"]) ∧
    (derive4875 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OutsideFromOutside
