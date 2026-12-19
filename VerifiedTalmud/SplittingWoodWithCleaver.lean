import VerifiedTalmud.Catalog
/-! 31a:8. No. A cleaver. -/
namespace Talmud.SplittingWoodWithCleaver
open Catalog

def words : List String := ["מתני׳", "אין", "מבקעין", "עצים", "לא", "מן", "הקורות", "ולא", "מן", "הקורה", "שנשברה", "ביו\"ט", "ואין", "מבקעין", "לא", "בקרדום", "ולא", "במגרה", "ולא", "במגל", "אלא", "בקופיץ:", "גמ׳"]

abbrev cleaver4184 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 8 = ["ואין", "מבקעין", "לא", "בקרדום", "ולא", "במגרה", "ולא", "במגל"]) ∧
    (cleaver4184 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 3 = ["אלא", "בקופיץ:", "גמ׳"]) ∧
    (cleaver4184 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SplittingWoodWithCleaver
