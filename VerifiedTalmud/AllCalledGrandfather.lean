import VerifiedTalmud.Catalog
/-! 21b:7. Relations: 0 father’s wife, 1 paternal grandfather’s, 2 maternal grandfather’s. Degree 1 is Torah law, 2 secondary. They are all called grandfather. -/
namespace Talmud.AllCalledGrandfather
open Catalog

def words : List String := ["אשת", "אביו", "ערוה", "אשת", "אבי", "אביו", "שניה", "וגזרו", "על", "אשת", "אבי", "אמו", "משום", "אשת", "אבי", "אביו", "וטעמא", "מאי", "כולהו", "דבי", "אבא", "רבה", "קרו", "ליה"]

abbrev degree2583 (relation : Nat) : Nat := if relation == 0 then 1 else 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["אשת", "אביו", "ערוה", "אשת", "אבי", "אביו", "שניה"]) ∧
    (degree2583 0 = 1 ∧ degree2583 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 9 = ["וגזרו", "על", "אשת", "אבי", "אמו", "משום", "אשת", "אבי", "אביו"]) ∧
    (degree2583 2 = degree2583 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllCalledGrandfather
