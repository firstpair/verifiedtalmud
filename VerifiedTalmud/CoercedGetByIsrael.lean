import VerifiedTalmud.Catalog
/-! 88b:2. The flag says whether by a Jewish court. Invalid. -/
namespace Talmud.CoercedGetByIsrael
open Catalog

def words : List String := ["מתני׳", "גט", "מעושה", "בישראל", "כשר", "ובעובדי", "כוכבים", "פסול", "ובעובדי", "כוכבים", "חובטין", "אותו", "ואומרים", "לו", "עשה", "מה", "שישראל", "אומרים", "לך", "(וכשר):"]

abbrev valid5357 (israel : Bool) : Bool := israel

theorem textualCase  :
    ((words.drop 1).take 4 = ["גט", "מעושה", "בישראל", "כשר"]) ∧
    (valid5357 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["ובעובדי", "כוכבים", "פסול"]) ∧
    (valid5357 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoercedGetByIsrael
