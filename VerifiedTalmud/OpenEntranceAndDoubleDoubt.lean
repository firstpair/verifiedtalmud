import VerifiedTalmud.Catalog
/-! 9a:1–2. The first flag records that the act took place while she was under him; the second that it was willing. Only both together forbid her. Of the four combinations of the two doubts, only one forbids her. -/
namespace Talmud.OpenEntranceAndDoubleDoubt
open Catalog

def paragraph1 : List String := ["האומר", "פתח", "פתוח", "מצאתי", "נאמן", "לאוסרה", "עליו"]
def paragraph2 : List String := ["ואמאי", "ספק", "ספיקא", "הוא", "ספק", "תחתיו", "ספק", "אין", "תחתיו", "ואם", "תמצא", "לומר", "תחתיו", "ספק", "באונס", "ספק", "ברצון"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (underHim willing : Bool) := underHim && willing

theorem textualCase (w : Bool) :
    ((words.drop 0).take 7 = ["האומר", "פתח", "פתוח", "מצאתי", "נאמן", "לאוסרה", "עליו"]) ∧
    (forbidden true true = true ∧ forbidden false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ספק", "תחתיו", "ספק", "אין", "תחתיו"]) ∧
    (([(true,true),(true,false),(false,true),(false,false)].filter (fun x => forbidden x.1 x.2)).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenEntranceAndDoubleDoubt
