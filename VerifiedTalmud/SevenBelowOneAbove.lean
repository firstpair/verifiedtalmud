import VerifiedTalmud.Catalog
/-! 55a:12. “As he did” makes all the acts equal: seven downward for each. One upward and seven downward, eight for each. -/
namespace Talmud.SevenBelowOneAbove
open Catalog

def words : List String := ["אדרבה", "דנין", "גופו", "מגופו", "ואין", "דנין", "גופו", "מעלמא", "תלמוד", "לומר", "ועשה", "את", "דמו", "כאשר", "עשה", "שאין", "תלמוד", "לומר", "כאשר", "עשה", "ומה", "ת\"ל", "כאשר", "עשה", "שיהיו", "כל", "עשיותיו", "שוות", "כשם.", "שלמטה", "בפר", "שבע", "כך", "למטה", "בשעיר", "שבע", "וכשם", "שלמעלה", "בשעיר", "אחת", "כך", "למעלה", "בפר", "אחת"]

abbrev below : Nat := 7
abbrev above : Nat := 1
abbrev sprinklings (up down : Nat) : Nat := up + down

theorem textualCase (b : Nat) :
    ((words.drop 29).take 7 = ["שלמטה", "בפר", "שבע", "כך", "למטה", "בשעיר", "שבע"]) ∧
    (b = below → b = 7) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

theorem consequence (s : Nat) :
    ((words.drop 36).take 8 = ["וכשם", "שלמעלה", "בשעיר", "אחת", "כך", "למעלה", "בפר", "אחת"]) ∧
    (s = sprinklings above below → s = 8) := by
  refine ⟨by decide, ?_⟩
  unfold sprinklings above below
  omega

end Talmud.SevenBelowOneAbove
