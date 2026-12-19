import VerifiedTalmud.Catalog
/-! 44b:1–2. Restore me to health. Do not prevent wine. -/
namespace Talmud.FlourAndOilDoNotPreventWine
open Catalog

def paragraph1 : List String := ["(ישעיהו", "לח,", "טז)", "ה'", "עליהם", "יחיו", "ולכל", "בהן", "חיי", "רוחי", "ותחלימני", "והחייני:"]
def paragraph2 : List String := ["מתני׳", "הסולת", "והשמן", "אין", "מעכבין", "את", "היין", "ולא", "היין", "מעכבן", "המתנות", "שעל", "המזבח", "החיצון", "אין", "מעכבות", "זו", "את", "זו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev prevents3502 : Bool := false

theorem textualCase  :
    ((words.drop 10).take 2 = ["ותחלימני", "והחייני:"]) ∧
    (prevents3502 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["הסולת", "והשמן", "אין", "מעכבין", "את", "היין"]) ∧
    (prevents3502 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlourAndOilDoNotPreventWine
