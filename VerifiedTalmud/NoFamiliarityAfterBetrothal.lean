import VerifiedTalmud.Catalog
/-! 65b:1. The flags say whether one follows Beit Hillel and whether she was only betrothed. He is not familiar with her. -/
namespace Talmud.NoFamiliarityAfterBetrothal
open Catalog

def words : List String := ["אמרינן", "הן", "הן", "עדי", "יחוד", "הן", "הן", "עדי", "ביאה", "ובית", "הלל", "סברי", "אמרינן", "הן", "הן", "עדי", "יחוד", "הן", "הן", "עדי", "ביאה", "ומודים", "ודאי", "בנתגרשה", "מן", "האירוסין", "דלא", "אמרינן", "הן", "הן", "עדי", "יחוד", "הן", "הן", "עדי", "ביאה", "מפני", "שאין", "לבו", "גס", "בה"]

abbrev seclusionProves3094 (hillel betrothedOnly : Bool) : Bool := hillel && !betrothedOnly

theorem textualCase  :
    ((words.drop 9).take 12 = ["ובית", "הלל", "סברי", "אמרינן", "הן", "הן", "עדי", "יחוד", "הן", "הן", "עדי", "ביאה"]) ∧
    (seclusionProves3094 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 5 = ["מפני", "שאין", "לבו", "גס", "בה"]) ∧
    (seclusionProves3094 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFamiliarityAfterBetrothal
