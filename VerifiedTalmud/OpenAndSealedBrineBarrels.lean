import VerifiedTalmud.Catalog
/-! 40a:1. One kilbit suffices in the sealed case and two are required in the open case. The count concerns this sign in brine. The apparent redundancy disappears when the two counts are attached to different containers. -/
namespace Talmud.OpenAndSealedBrineBarrels
open Catalog

def words : List String := ["שוטטות", "בו", "השתא", "כילבית", "אחת", "אמרת", "שרי", "שתי", "כילביות", "מבעיא", "לא", "קשיא", "כאן", "בפתוחות", "כאן", "בסתומות"]

abbrev sealed73 (n : Nat) := 1 ≤ n
abbrev opened73 (n : Nat) := 2 ≤ n

theorem textualCase (n : Nat) :
    ((words.drop 2).take 8 = ["השתא", "כילבית", "אחת", "אמרת", "שרי", "שתי", "כילביות", "מבעיא"] ∧
     (words.drop 12).take 4 = ["כאן", "בפתוחות", "כאן", "בסתומות"]) ∧
    ((sealed73 n ∧ ¬ opened73 n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold sealed73 opened73
  omega

theorem consequence (n : Nat) :
    ((words.drop 3).take 7 = ["כילבית", "אחת", "אמרת", "שרי", "שתי", "כילביות", "מבעיא"]) ∧
    (opened73 (n+1) ↔ sealed73 n) := by
  refine ⟨by decide, ?_⟩
  unfold opened73 sealed73
  omega

end Talmud.OpenAndSealedBrineBarrels
