import VerifiedTalmud.Catalog
/-! 66a:6–7. Each week has seven days. Number the day of reaping as the first of the count. -/
namespace Talmud.SevenCompleteWeeks
open Catalog

def paragraph6 : List String := ["תלמוד", "לומר", "(דברים", "טז,", "ט)", "מהחל", "חרמש", "בקמה", "תחל", "לספור", "אי", "מהחל", "חרמש", "תחל", "לספור", "יכול", "יקצור", "ויספור", "ואימתי", "שירצה", "יביא", "תלמוד", "לומר", "מיום", "הביאכם"]
def paragraph7 : List String := ["אי", "מיום", "הביאכם", "יכול", "יקצור", "ויספור", "ויביא", "ביום", "תלמוד", "לומר", "(ויקרא", "כג,", "טו)", "שבע", "שבתות", "תמימות", "תהיינה", "אימתי", "אתה", "מוצא", "שבע", "שבתות", "תמימות", "בזמן", "שאתה", "מתחיל", "לימנות", "מבערב"]

def words : List String := paragraph6 ++ paragraph7


theorem textualCase (w : Nat) :
    ((words.drop 38).take 4 = ["שבע", "שבתות", "תמימות", "תהיינה"]) ∧
    (w = 7 → 7 * w = 49) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Nat) :
    ((words.drop 5).take 5 = ["מהחל", "חרמש", "בקמה", "תחל", "לספור"]) ∧
    (r = 1 → r + 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenCompleteWeeks
