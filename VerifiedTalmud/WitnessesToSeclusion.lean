import VerifiedTalmud.Catalog
/-! 65a:23. Witnesses to seclusion only; the flag says whether one follows Beit Shammai. No. -/
namespace Talmud.WitnessesToSeclusion
open Catalog

def words : List String := ["אלא", "הכא", "במאי", "עסקינן", "כגון", "דאיכא", "עדי", "יחוד", "וליכא", "עדי", "ביאה", "בית", "שמאי", "סברי", "לא"]

abbrev betrothed2963 (shammai : Bool) : Bool := !shammai

theorem textualCase  :
    ((words.drop 4).take 7 = ["כגון", "דאיכא", "עדי", "יחוד", "וליכא", "עדי", "ביאה"]) ∧
    (betrothed2963 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["בית", "שמאי", "סברי", "לא"]) ∧
    (betrothed2963 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesToSeclusion
