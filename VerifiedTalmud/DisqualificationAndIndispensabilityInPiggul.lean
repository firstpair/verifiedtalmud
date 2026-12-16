import VerifiedTalmud.Catalog
/-! 13b:13–14. For the peace offering, hold all other requirements fixed. An independent disqualification defeats the result even with intent beyond the allotted time. The criterion transfers. With no independent defect and with late intent, the outcome turns on whether the rite is indispensable for that offering. -/
namespace Talmud.DisqualificationAndIndispensabilityInPiggul
open Catalog

def paragraph13 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "דבר", "הפוסל", "בהן", "מוציאם", "מידי", "פיגול", "דבר", "המעכב", "בהן", "מביאן", "לידי", "פיגול"]
def paragraph14 : List String := ["הכא", "נמי", "דבר", "הפוסל", "בה", "מוציא", "מידי", "פיגול", "דבר", "המעכב", "בה", "מביאה", "לידי", "פיגול"]

def words : List String := paragraph13 ++ paragraph14
abbrev piggul117 (essential late otherDefect : Bool) := essential && late && !otherDefect

theorem textualCase (e t : Bool) :
    ((words.drop 5).take 6 = ["דבר", "הפוסל", "בהן", "מוציאם", "מידי", "פיגול"] ∧
     (words.drop 11).take 6 = ["דבר", "המעכב", "בהן", "מביאן", "לידי", "פיגול"]) ∧
    (piggul117 e t true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

theorem consequence (e : Bool) :
    ((words.drop 17).take 14 = ["הכא", "נמי", "דבר", "הפוסל", "בה", "מוציא", "מידי", "פיגול", "דבר", "המעכב", "בה", "מביאה", "לידי", "פיגול"]) ∧
    (piggul117 e true false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DisqualificationAndIndispensabilityInPiggul
