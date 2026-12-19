import VerifiedTalmud.Catalog
/-! 16a:15. Fine. Difficult. -/
namespace Talmud.BullButNotItsBlood
open Catalog

def words : List String := ["וכי", "תימא", "ה\"נ", "בשתי", "דעות", "הניחא", "למאן", "דאמר", "בפר", "ואפי'", "בדמו", "של", "פר", "אלא", "למ\"ד", "בפר", "ולא", "בדמו", "של", "פר", "מאי", "איכא", "למימר"]

abbrev explained4943 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 8 = ["הניחא", "למאן", "דאמר", "בפר", "ואפי'", "בדמו", "של", "פר"]) ∧
    (explained4943 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 10 = ["אלא", "למ\"ד", "בפר", "ולא", "בדמו", "של", "פר", "מאי", "איכא", "למימר"]) ∧
    (explained4943 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullButNotItsBlood
