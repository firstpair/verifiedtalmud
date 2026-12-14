import VerifiedTalmud.Catalog
/-! 30b:9. The second flag records that his earlier immersion was meant for entering the Temple. The first flag marks a leper; the second is the wider wording. -/
namespace Talmud.ImmersionWithTheTempleInMind
open Catalog

def words : List String := ["אלא", "אידי", "ואידי", "דלא", "אסח", "דעתיה", "ולא", "קשיא", "הא", "דטביל", "על", "דעת", "ביאת", "מקדש", "הא", "דלא", "טביל", "על", "דעת", "ביאת", "מקדש", "ואב\"א", "תני", "לא", "מצורעין", "אמרו", "אלא", "כל", "אדם"]

abbrev needsImmersion (attentive forTemple : Bool) := !(attentive && forTemple)
abbrev applies (leper everyone : Bool) := leper || everyone

theorem textualCase (t : Bool) :
    ((words.drop 8).take 13 = ["הא", "דטביל", "על", "דעת", "ביאת", "מקדש", "הא", "דלא", "טביל", "על", "דעת", "ביאת", "מקדש"]) ∧
    (needsImmersion true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    ((words.drop 23).take 6 = ["לא", "מצורעין", "אמרו", "אלא", "כל", "אדם"]) ∧
    (applies false e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ImmersionWithTheTempleInMind
