import VerifiedTalmud.Catalog
/-! 8a:1. The frontplate bears one mention of the Name. The predicate encodes the threshold used in this comparison. Model the stated a fortiori premise by monotonicity in the number of mentions. The argument concerns these two objects. -/
namespace Talmud.OneMentionOnTheFrontplate
open Catalog

def words : List String := ["ומה", "ציץ", "שאין", "בו", "אלא", "אזכרה", "אחת", "אמרה", "תורה", "על", "מצחו", "תמיד", "שלא", "יסיח", "דעתו", "ממנו", "תפילין", "שיש", "בהן", "אזכרות", "הרבה", "על", "אחת", "כמה", "וכמה"]

abbrev attention (mentions : Nat) : Prop := 1 ≤ mentions

theorem textualCase  :
    ((words.drop 1).take 6 = ["ציץ", "שאין", "בו", "אלא", "אזכרה", "אחת"] ∧
     (words.drop 12).take 4 = ["שלא", "יסיח", "דעתו", "ממנו"]) ∧
    (attention 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 16).take 9 = ["תפילין", "שיש", "בהן", "אזכרות", "הרבה", "על", "אחת", "כמה", "וכמה"]) ∧
    (1 < n → attention n) := by
  refine ⟨by decide, ?_⟩
  unfold attention; omega

end Talmud.OneMentionOnTheFrontplate
