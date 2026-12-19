import VerifiedTalmud.Catalog
/-! 70b:1–2. The flag says whether from a gentile. Allowed. -/
namespace Talmud.IronFlockFromGentiles
open Catalog

def paragraph1 : List String := ["מתני׳", "אין", "מקבלין", "צאן", "ברזל", "מישראל", "מפני", "שהוא", "רבית", "אבל", "מקבלין", "צאן", "ברזל", "מן", "העכו\"ם"]
def paragraph2 : List String := ["ולוין", "מהן", "ומלוין", "אותן", "ברבית", "וכן", "בגר", "תושב", "מלוה", "ישראל", "מעותיו", "של", "עכו\"ם", "מדעת", "העכו\"ם", "אבל", "לא", "מדעת", "ישראל:"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowed4011 (gentile : Bool) : Bool := gentile

theorem textualCase  :
    ((words.drop 1).take 8 = ["אין", "מקבלין", "צאן", "ברזל", "מישראל", "מפני", "שהוא", "רבית"]) ∧
    (allowed4011 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["אבל", "מקבלין", "צאן", "ברזל", "מן", "העכו\"ם"]) ∧
    (allowed4011 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IronFlockFromGentiles
