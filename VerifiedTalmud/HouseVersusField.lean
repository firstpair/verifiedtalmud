import VerifiedTalmud.Catalog
/-! 101b:1–2. The flag says whether a house. Settling the land. -/
namespace Talmud.HouseVersusField
open Catalog

def paragraph1 : List String := ["בבית", "שומעין", "לו", "בשדה", "אין", "שומעין", "לו"]
def paragraph2 : List String := ["בשדה", "מ\"ט", "משום", "ישוב", "א\"י", "איכא", "דאמרי", "משום", "כחשא", "דארעא", "מאי", "בינייהו", "איכא", "בינייהו", "חוצה", "לארץ:"]

def words : List String := paragraph1 ++ paragraph2
abbrev heeded4767 (house : Bool) : Bool := house

theorem textualCase  :
    ((words.drop 0).take 7 = ["בבית", "שומעין", "לו", "בשדה", "אין", "שומעין", "לו"]) ∧
    (heeded4767 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["משום", "ישוב", "א\"י"]) ∧
    (heeded4767 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseVersusField
