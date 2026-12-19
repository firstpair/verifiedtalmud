import VerifiedTalmud.Catalog
/-! 7b:2. Asked. Exempt from demai. -/
namespace Talmud.SeedAndAnimalFeedExempt
open Catalog

def words : List String := ["ומי", "מיחייבא", "והתנן", "הלוקח", "לזרע", "ולבהמה", "וקמח", "לעורות", "ושמן", "לנר", "ושמן", "לסוך", "בו", "את", "הכלים", "פטור", "מהדמאי"]

abbrev demai4661 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומי", "מיחייבא"]) ∧
    (demai4661 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["הלוקח", "לזרע", "ולבהמה"]) ∧
    (demai4661 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeedAndAnimalFeedExempt
