import VerifiedTalmud.Catalog
/-! 168a:17. He brings witnesses who remember the document. The flags mark an erased note and its confirmation in court. It writes a confirmation that the note of so-and-so was erased on such a day; without it the erased note is worthless. -/
namespace Talmud.ErasedNoteConfirmedByWitnesses
open Catalog

def words : List String := ["מתני׳", "מי", "שנמחק", "שטר", "חובו", "מעמיד", "עליו", "עדים", "ובא", "לפני", "בית", "דין", "ועושין", "לו", "קיום", "איש", "פלוני", "בן", "פלוני", "נמחק", "שטרו", "ביום", "פלוני"]

abbrev collectible (erased confirmed : Bool) : Bool := !erased || confirmed

theorem textualCase (c : Bool) :
    ((words.drop 5).take 3 = ["מעמיד", "עליו", "עדים"]) ∧
    (collectible true true = true ∧ collectible false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 12).take 3 = ["ועושין", "לו", "קיום"]) ∧
    (collectible true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ErasedNoteConfirmedByWitnesses
