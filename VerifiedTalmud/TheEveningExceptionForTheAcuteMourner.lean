import VerifiedTalmud.Catalog
/-! 91b:17. Consider only the same day and the following evening in this mishna, with all unrelated qualifications assumed. Compare the stated exception with the restriction on other sacred foods within that interval. -/
namespace Talmud.TheEveningExceptionForTheAcuteMourner
open Catalog

def words : List String := ["מתני׳", "אונן", "טובל", "ואוכל", "את", "פסחו", "לערב", "אבל", "לא", "בקדשים", "השומע", "על", "מתו"]

abbrev permitted (paschal immersed evening : Bool) := paschal && immersed && evening

theorem textualCase (i e : Bool) :
    ((words.drop 1).take 6 = ["אונן", "טובל", "ואוכל", "את", "פסחו", "לערב"]) ∧
    (permitted true i e = true ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

theorem consequence (i e : Bool) :
    ((words.drop 7).take 3 = ["אבל", "לא", "בקדשים"]) ∧
    (permitted true i e ≠ permitted false i e ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.TheEveningExceptionForTheAcuteMourner
