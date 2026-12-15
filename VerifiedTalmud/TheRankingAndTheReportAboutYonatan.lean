import VerifiedTalmud.Catalog
/-! 134a:9. Use an abstract ordered measure of attainment. The inference assumes the ranking respects that measure. No numerical achievement is attributed to either student. Verify that the study setting precedes the universal phrase about birds. This records the account as transmitted. -/
namespace Talmud.TheRankingAndTheReportAboutYonatan
open Catalog

def words : List String := ["וכי", "מאחר", "דקטן", "שבכולם", "כן", "גדול", "שבכולם", "על", "אחת", "כמה", "וכמה", "אמרו", "עליו", "על", "יונתן", "בן", "עוזיאל", "בשעה", "שיושב", "ועוסק", "בתורה", "כל", "עוף", "שפורח", "עליו", "נשרף:"]

abbrev atLeast74 (lesser greater : Nat) := lesser ≤ greater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan-b-uziel» then decide ((words.drop 14).take 3 = ["יונתן", "בן", "עוזיאל"]) else
  false

theorem textualCase (l g k : Nat) :
    (inPassage «rabbi-yonatan-b-uziel» = true ∧
     (words.drop 0).take 11 = ["וכי", "מאחר", "דקטן", "שבכולם", "כן", "גדול", "שבכולם", "על", "אחת", "כמה", "וכמה"]) ∧
    (atLeast74 l g → k ≤ l → k ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold atLeast74
  omega

theorem consequence  :
    (inPassage «rabbi-yonatan-b-uziel» = true ∧
     (words.drop 11).take 6 = ["אמרו", "עליו", "על", "יונתן", "בן", "עוזיאל"] ∧
     (words.drop 17).take 9 = ["בשעה", "שיושב", "ועוסק", "בתורה", "כל", "עוף", "שפורח", "עליו", "נשרף:"]) ∧
    (words.idxOf "יונתן" < words.idxOf "בשעה" ∧ words.idxOf "בשעה" < words.idxOf "בתורה" ∧ words.idxOf "בתורה" < words.idxOf "כל" ∧ words.getLast? = some "נשרף:") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRankingAndTheReportAboutYonatan
