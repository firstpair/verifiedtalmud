import VerifiedTalmud.Catalog
/-! 37b:17. The flag marks Beit Shammai; the number counts missing vertebrae. Beit Shammai require two, Beit Hillel one. Beit Shammai require a hole the size of a drill; Beit Hillel require as much as would kill a living person if removed. On Beit Hillel’s view only the lethal measure counts. -/
namespace Talmud.SpineAndSkullDeficiency
open Catalog

def words : List String := ["דתנן", "השדרה", "והגולגולת", "שחסרו", "כמה", "חסרון", "בשדרה", "ולא", "יהא", "מטמא", "באהל", "בש\"א", "שתי", "חוליות", "וב\"ה", "אומרים", "חוליא", "אחת", "ובגולגולת", "ב\"ש", "אומרים", "כמלא", "מקדח", "וב\"ה", "אומרים", "כדי", "שינטל", "מן", "החי", "וימות"]

abbrev spineRemoves (shammai : Bool) (missing : Nat) : Bool := if shammai then decide (missing ≥ 2) else decide (missing ≥ 1)
abbrev skullRemoves (shammai drillSized lethal : Bool) : Bool := if shammai then drillSized else lethal

theorem textualCase  :
    ((words.drop 4).take 7 = ["כמה", "חסרון", "בשדרה", "ולא", "יהא", "מטמא", "באהל"]) ∧
    (spineRemoves true 1 = false ∧ spineRemoves true 2 = true ∧ spineRemoves false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d l : Bool) :
    ((words.drop 25).take 5 = ["כדי", "שינטל", "מן", "החי", "וימות"]) ∧
    (skullRemoves false d l = l) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.SpineAndSkullDeficiency
