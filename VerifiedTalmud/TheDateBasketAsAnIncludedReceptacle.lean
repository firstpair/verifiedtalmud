import VerifiedTalmud.Catalog
/-! 78a:10–11. Assume effective delivery apart from the location issue. The extension matters only when neither named location already suffices. The date container is included by similarity to her ordinary basket. The explanation relies on the lack of objection to its place. -/
namespace Talmud.TheDateBasketAsAnIncludedReceptacle
open Catalog

def paragraph10 : List String := ["תניא", "נמי", "הכי", "זרקו", "לה", "לתוך", "חיקה", "או", "לתוך", "קלתה", "או", "לתוך", "כל", "דבר", "שהוא", "כקלתה", "הרי", "זו", "מגורשת"]
def paragraph11 : List String := ["כל", "דבר", "שהוא", "כקלתה", "לאיתויי", "מאי", "לאיתויי", "טסקא", "דאכלה", "בה", "תמרי:"]

def words : List String := paragraph10 ++ paragraph11
abbrev received141 (lap basket similar : Bool) := lap || basket || similar

theorem textualCase (l b : Bool) :
    ((words.drop 3).take 7 = ["זרקו", "לה", "לתוך", "חיקה", "או", "לתוך", "קלתה"] ∧
     (words.drop 10).take 6 = ["או", "לתוך", "כל", "דבר", "שהוא", "כקלתה"]) ∧
    (received141 l b true ≠ received141 l b false ↔ l = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence  :
    ((words.drop 25).take 5 = ["לאיתויי", "טסקא", "דאכלה", "בה", "תמרי:"]) ∧
    (received141 false false true = true ∧ received141 false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDateBasketAsAnIncludedReceptacle
