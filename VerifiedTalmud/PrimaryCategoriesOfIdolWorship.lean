import VerifiedTalmud.Catalog
/-! 62a:17–18. “One” is a complete slaughter; “from one” is cutting one of the two signs, part of the act; k is the number of signs cut in a partial act. The primary categories are sacrificing, burning incense, pouring a libation and bowing, four in all; n counts the distinct primary categories one transgressed. -/
namespace Talmud.PrimaryCategoriesOfIdolWorship
open Catalog

def paragraph17 : List String := ["חילוק", "מלאכות", "דעבודת", "כוכבים", "נמי", "תיפוק", "ליה", "מאחת", "מהנה", "אחת", "זביחה", "מאחת", "סימן", "אחד"]
def paragraph18 : List String := ["הנה", "אבות", "זיבוח", "קיטור", "ניסוך", "והשתחואה", "מהנה", "תולדות", "שבר", "מקל", "לפניה"]

def words : List String := paragraph17 ++ paragraph18
abbrev primaries : Nat := 4
abbrev signs : Nat := 2

theorem textualCase (k : Nat) :
    ((words.drop 9).take 5 = ["אחת", "זביחה", "מאחת", "סימן", "אחד"]) ∧
    (0 < k → k < signs → k = 1) := by
  refine ⟨by decide, ?_⟩
  unfold signs
  omega

theorem consequence (n : Nat) :
    ((words.drop 14).take 6 = ["הנה", "אבות", "זיבוח", "קיטור", "ניסוך", "והשתחואה"]) ∧
    (n ≤ primaries → n < 5) := by
  refine ⟨by decide, ?_⟩
  unfold primaries
  omega

end Talmud.PrimaryCategoriesOfIdolWorship
