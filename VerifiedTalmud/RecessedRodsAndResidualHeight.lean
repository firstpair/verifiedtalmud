import VerifiedTalmud.Catalog
/-! 96a:19–22. Measure aggregate rod height and recess depth in the same subdivisions. Use a positive residual lift smaller than one handbreadth. Bowls within the bread profile add no separate height. -/
namespace Talmud.RecessedRodsAndResidualHeight
open Catalog

def paragraph19 : List String := ["והאיכא", "קנים", "קנים", "שקועי", "משקע", "להו"]
def paragraph20 : List String := ["מאי", "טעמא", "משום", "איעפושי", "לחם", "סוף", "סוף", "קא", "מיעפש", "לחם", "דמגבה", "ליה", "פורתא"]
def paragraph21 : List String := ["והאיכא", "ההוא", "פורתא", "כיון", "דלא", "הוי", "טפח", "לא", "חשיב", "ליה"]
def paragraph22 : List String := ["והאיכא", "בזיכין", "בגוויה", "דלחם", "הוו", "יתבי", "ולבהדי", "לחם", "הוו", "קיימי", "והאיכא", "קרנות", "קרנות", "לגוויה", "דלחם", "כייף", "להו", "ולחם", "עלייהו", "נח", "ליה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev liftUnits (rods recess : Nat) := rods - recess
abbrev belowHandbreadth (rods recess unit : Nat) := liftUnits rods recess < unit

theorem textualCase (r d : Nat) :
    ((words.drop 2).take 4 = ["קנים", "שקועי", "משקע", "להו"] ∧
     (words.drop 16).take 3 = ["דמגבה", "ליה", "פורתא"]) ∧
    (0 < liftUnits r d ↔ d < r) := by
  refine ⟨by decide, ?_⟩
  unfold liftUnits
  omega

theorem consequence (r d u : Nat) :
    ((words.drop 22).take 7 = ["כיון", "דלא", "הוי", "טפח", "לא", "חשיב", "ליה"] ∧
     (words.drop 31).take 4 = ["בגוויה", "דלחם", "הוו", "יתבי"]) ∧
    (0 < liftUnits r d ∧ belowHandbreadth r d u ↔ d < r ∧ r < d+u) := by
  refine ⟨by decide, ?_⟩
  unfold belowHandbreadth liftUnits
  omega

end Talmud.RecessedRodsAndResidualHeight
