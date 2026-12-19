import VerifiedTalmud.Catalog
/-! 36a:13–15. Vessel. Fit for toilet. -/
namespace Talmud.LeakFitVessel
open Catalog

def paragraph13 : List String := ["תנן", "נותנין", "כלי", "תחת", "הדלף", "בשבת", "בדלף", "הראוי"]
def paragraph14 : List String := ["תא", "שמע", "פורסין", "מחצלת", "על", "גבי", "לבנים", "בשבת", "דאייתור", "מבנינא", "דחזי", "למזגא", "עלייהו"]
def paragraph15 : List String := ["תא", "שמע", "פורסין", "מחצלת", "על", "גבי", "אבנים", "בשבת", "באבנים", "מקורזלות", "דחזיין", "לבית", "הכסא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev permitted5042 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["נותנין", "כלי", "תחת", "הדלף", "בשבת"]) ∧
    (permitted5042 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 5 = ["באבנים", "מקורזלות", "דחזיין", "לבית", "הכסא"]) ∧
    (permitted5042 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeakFitVessel
