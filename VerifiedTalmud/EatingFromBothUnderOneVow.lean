import VerifiedTalmud.Catalog
/-! 22a:11. The objection to Rav Pappa assumes an eating measure. Compare two separately worded restrictions with one covering both sources. This tests the baraita’s proposal before Rabbi Meir’s comparison. Under Rav Pineḥas’s account separate offerings prevent combining for oaths. Hold the total exactly at the threshold. A genuine split distinguishes the two operations. -/
namespace Talmud.EatingFromBothUnderOneVow
open Catalog

def words : List String := ["דאמר", "אכילה", "מזו", "עלי", "קונם", "אכילה", "מזו", "עלי", "קונם", "אי", "הכי", "אמאי", "מצטרפות", "סוף", "סוף", "זיל", "להכא", "ליכא", "שיעורא", "וזיל", "להכא", "ליכא", "שיעורא", "דאמר", "אכילה", "משתיהן", "עלי", "קונם"]
def context22ap9 : List String := ["אמר", "רב", "פפא", "מחלוקת", "בשבועות", "אבל", "בקונמות", "דברי", "הכל", "בכל", "שהוא", "מאי", "טעמא", "קונמות", "נמי", "כיון", "דלא", "קא", "מדכר", "שמא", "דאכילה", "כדמפרש", "דמי"]
def context22ap10 : List String := ["מיתיבי", "שני", "קונמות", "מצטרפין", "שתי", "שבועות", "אין", "מצטרפות", "ר'", "מאיר", "אומר", "קונמות", "כשבועות", "ואי", "סלקא", "דעתך", "חייב", "בכל", "שהוא", "למה", "לי", "לצרף"]
def context22ap12 : List String := ["דכוותה", "גבי", "שבועות", "דאמר", "שבועה", "שלא", "אוכל", "משתיהן", "אמאי", "אין", "מצטרפין", "אמר", "רב", "פנחס", "שאני", "שבועות", "מתוך", "שחלוקות", "לחטאות", "אין", "מצטרפות"]


def reached (together : Bool) (a b bound : Nat) :=
  if together then decide (bound ≤ a+b) else decide (bound ≤ a ∨ bound ≤ b)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context22ap9.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-meir» then decide ((context22ap10.drop 8).take 3 = ["ר'", "מאיר", "אומר"]) else
  if p = «rav-pinehas» then decide ((context22ap12.drop 11).take 3 = ["אמר", "רב", "פנחס"]) else
  false

theorem whereCombinationMatters (a b k : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 8 = ["זיל", "להכא", "ליכא", "שיעורא", "וזיל", "להכא", "ליכא", "שיעורא"]) ∧
    (reached true a b k ≠ reached false a b k ↔ a < k ∧ b < k ∧ k ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  by_cases h : k ≤ a+b <;> by_cases i : k ≤ a <;> by_cases j : k ≤ b <;> simp [reached, h, i, j] <;> omega

theorem separateOfferings (a b k : Nat) :
    (inPassage «rav-pinehas» = true ∧
     (context22ap12.drop 16).take 5 = ["מתוך", "שחלוקות", "לחטאות", "אין", "מצטרפות"] ∧
     (words.drop 23).take 5 = ["דאמר", "אכילה", "משתיהן", "עלי", "קונם"]) ∧
    (a+b = k → (reached false a b k = false ↔ 0 < a ∧ 0 < b)) := by
  refine ⟨by decide, ?_⟩
  simp [reached] <;> omega

end Talmud.EatingFromBothUnderOneVow
