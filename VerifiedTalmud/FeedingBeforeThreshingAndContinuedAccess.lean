import VerifiedTalmud.Catalog
/-! 90b:8. The first response turns on actual eating. In a fixed appetite example, prior intake below appetite leaves a positive remainder. The alternative allows offering straw beforehand. Model one possible outcome in equivalent units of appetite without assuming any restriction on access during threshing. -/
namespace Talmud.FeedingBeforeThreshingAndContinuedAccess
open Catalog

def words : List String := ["שאני", "התם", "דקא", "אכלה", "איבעית", "אימא", "רשאי", "בעה\"ב", "להתיר", "פקיע", "עמיר", "לפני", "בהמה", "מעיקרא", "כדי", "שלא", "תאכל", "הרבה", "מן", "הדישה"]

abbrev consumed117 (appetite straw : Nat) := appetite - straw

theorem textualCase (a s : Nat) :
    ((words.drop 0).take 4 = ["שאני", "התם", "דקא", "אכלה"]) ∧
    (s < a → 0 < consumed117 a s) := by
  refine ⟨by decide, ?_⟩
  unfold consumed117
  omega

theorem consequence (a s : Nat) :
    ((words.drop 4).take 16 = ["איבעית", "אימא", "רשאי", "בעה\"ב", "להתיר", "פקיע", "עמיר", "לפני", "בהמה", "מעיקרא", "כדי", "שלא", "תאכל", "הרבה", "מן", "הדישה"]) ∧
    (0 < s → s < a → 0 < consumed117 a s ∧ consumed117 a s < consumed117 a 0) := by
  refine ⟨by decide, ?_⟩
  unfold consumed117
  omega

end Talmud.FeedingBeforeThreshingAndContinuedAccess
