import VerifiedTalmud.Catalog
/-! 27a:1–2. Assume otherwise proper service and consumption meeting the independent conditions. False for time denotes the wrong-place alternative. The earlier disqualifying intention persists through both alternatives. -/
namespace Talmud.PriorDefectAndLaterIntent
open Catalog

def paragraph1 : List String := ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת", "חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]
def paragraph2 : List String := ["למחר", "פסול", "חזר", "וחישב", "בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]

def words : List String := paragraph1 ++ paragraph2
abbrev piggul (priorDefect wrongTime : Bool) := wrongTime && !priorDefect
abbrev karet (priorDefect wrongTime ate : Bool) := piggul priorDefect wrongTime && ate

theorem textualCase (t : Bool) :
    ((words.drop 0).take 6 = ["חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"] ∧
     (words.drop 6).take 6 = ["חוץ", "לזמנו", "פיגול", "וחייבין", "עליו", "כרת"]) ∧
    (karet false t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t a : Bool) :
    ((words.drop 12).take 14 = ["למחר", "פסול", "חזר", "וחישב", "בין", "חוץ", "לזמנו", "בין", "חוץ", "למקומו", "פסול", "ואין", "בו", "כרת"]) ∧
    (piggul true t = false ∧ karet true t a = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.PriorDefectAndLaterIntent
