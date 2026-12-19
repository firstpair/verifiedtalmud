import VerifiedTalmud.Catalog
/-! 8a:1. To Beit Shammai. The eighty-first night. -/
namespace Talmud.EightyFirstNight
open Catalog

def words : List String := ["גמ׳", "תניא", "אמרו", "להן", "ב\"ה", "לב\"ש", "הרי", "הוא", "אומר", "(ויקרא", "יב,", "ו)", "לבת", "לרבות", "אור", "שמונים", "ואחד"]

abbrev night3604 : Nat := 81

theorem textualCase  :
    ((words.drop 2).take 4 = ["אמרו", "להן", "ב\"ה", "לב\"ש"]) ∧
    (night3604 = 81) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["לבת", "לרבות", "אור", "שמונים", "ואחד"]) ∧
    (night3604 = 81) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightyFirstNight
