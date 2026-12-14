import VerifiedTalmud.Catalog
/-! 23b:11. The whole tithe is to be brought to the storehouse. The phrase “without enough” is read as lips wearing out from saying enough. Rami bar Rav, who explains it, has no catalog entry under that name. -/
namespace Talmud.BlessingBeyondEnough
open Catalog

def words : List String := ["הבאת", "מעשר", "דכתיב", "(מלאכי", "ג,", "י)", "הביאו", "את", "כל", "המעשר", "אל", "בית", "האוצר", "ויהי", "טרף", "בביתי", "ובחנוני", "נא", "בזאת", "אמר", "ה'", "צבאות", "אם", "לא", "אפתח", "לכם", "את", "ארובות", "השמים", "והריקותי", "לכם", "ברכה", "עד", "בלי", "די", "מאי", "עד", "בלי", "די", "אמר", "רמי", "בר", "רב", "עד", "שיבלו", "שפתותיכם", "מלומר", "די"]

abbrev blessed (broughtWholeTithe toStorehouse : Bool) := broughtWholeTithe && toStorehouse
abbrev stillPouring (saysEnough lipsWornOut : Bool) := !(saysEnough && lipsWornOut)

theorem textualCase (w s : Bool) :
    ((words.drop 6).take 7 = ["הביאו", "את", "כל", "המעשר", "אל", "בית", "האוצר"]) ∧
    (blessed w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 43).take 5 = ["עד", "שיבלו", "שפתותיכם", "מלומר", "די"]) ∧
    (stillPouring true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BlessingBeyondEnough
