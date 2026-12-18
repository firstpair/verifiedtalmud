import VerifiedTalmud.Catalog
/-! 157a:5. The flag says whether there is a note. Only free property. -/
namespace Talmud.NoteCollectsFromLiened
open Catalog

def words : List String := ["גמ׳", "תנן", "התם", "המלוה", "את", "חבירו", "בשטר", "גובה", "מנכסים", "משועבדים", "על", "ידי", "עדים", "גובה", "מנכסים", "בני", "חורין"]

abbrev fromLiened3405 (note : Bool) : Bool := note

theorem textualCase  :
    ((words.drop 3).take 7 = ["המלוה", "את", "חבירו", "בשטר", "גובה", "מנכסים", "משועבדים"]) ∧
    (fromLiened3405 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["על", "ידי", "עדים", "גובה", "מנכסים", "בני", "חורין"]) ∧
    (fromLiened3405 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoteCollectsFromLiened
