import VerifiedTalmud.Catalog
/-! 29b:6. Assume an otherwise qualifying utterance by the person. Vary witness fitness and presence in court. The coordinates designate lashes for deliberate violation and a sliding scale offering for inadvertence. -/
namespace Talmud.PersonalUtteranceAndTestimonialStatus
open Catalog

def words : List String := ["מתני׳", "שבועת", "ביטוי", "נוהגת", "באנשים", "ובנשים", "בקרובים", "וברחוקים", "בכשרין", "ובפסולין", "בפני", "בית", "דין", "ושלא", "בפני", "בית", "דין", "מפי", "עצמו", "וחייבין", "על", "זדונה", "מכות", "ועל", "שגגתה", "קרבן", "עולה", "ויורד"]

abbrev applies (self _fit _court : Bool) := self
abbrev sanction (deliberate : Bool) := (deliberate, !deliberate)

theorem textualCase (f c : Bool) :
    ((words.drop 8).take 11 = ["בכשרין", "ובפסולין", "בפני", "בית", "דין", "ושלא", "בפני", "בית", "דין", "מפי", "עצמו"]) ∧
    (applies true f c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (d : Bool) :
    ((words.drop 23).take 5 = ["ועל", "שגגתה", "קרבן", "עולה", "ויורד"]) ∧
    ((sanction d).1 ≠ (sanction d).2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PersonalUtteranceAndTestimonialStatus
