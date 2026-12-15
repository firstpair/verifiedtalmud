import VerifiedTalmud.Catalog
/-! 71b:1–2. Count the three censured practices in the first paragraph as fixed. Removing reaping leaves three practices in each group. -/
namespace Talmud.RemovingReapingFromTheJerichoCount
open Catalog

def paragraph1 : List String := ["מתירין", "גמזיות", "של", "הקדש", "של", "חרוב", "ושל", "שקמה", "ופורצין", "פרצות", "בגנותיהן", "ובפרדסותיהן", "כדי", "להאכיל", "נשר", "לעניים", "בשני", "בצורת", "בשבתות", "ובימים", "טובים", "ונותנין", "פאה", "לירק", "ומיחו", "בידם"]
def paragraph2 : List String := ["וליטעמיך", "ששה", "שבעה", "הוו", "אלא", "סמי", "מכאן", "קצירה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev corrected60 (listed removed : Nat) := listed - removed
abbrev total60 (unchallenged : Nat) := unchallenged + 3

theorem textualCase (u : Nat) :
    ((words.drop 21).take 5 = ["ונותנין", "פאה", "לירק", "ומיחו", "בידם"] ∧
     (words.drop 26).take 4 = ["וליטעמיך", "ששה", "שבעה", "הוו"]) ∧
    (total60 u = 7 ↔ u = 4) := by
  refine ⟨by decide, ?_⟩
  unfold total60
  omega

theorem consequence (n : Nat) :
    ((words.drop 30).take 4 = ["אלא", "סמי", "מכאן", "קצירה:"]) ∧
    (total60 (corrected60 4 n) = 6 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold total60 corrected60
  omega

end Talmud.RemovingReapingFromTheJerichoCount
