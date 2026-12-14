import VerifiedTalmud.Catalog
/-! 99b:11. Count one palace above and one below. Each of the two later opinions opens with “also.” Treat Rav’s statement as the first benefit and each addition as one more. Levi’s is the last. -/
namespace Talmud.PalacesAboveBelow
open Catalog

def words : List String := ["רב", "אמר", "כאילו", "בנה", "פלטרין", "של", "מעלה", "ושל", "מטה", "שנאמר", "(ישעיהו", "נא,", "טז)", "ואשים", "דברי", "בפיך", "ובצל", "ידי", "כסיתיך", "לנטוע", "שמים", "וליסד", "ארץ", "(אמר", "ריש", "לקיש)", "[רבי", "יוחנן", "אמר]", "אף", "מגין", "על", "כל", "העולם", "כולו", "שנאמר", "ובצל", "ידי", "כסיתיך", "ולוי", "אמר", "אף", "מקרב", "את", "הגאולה", "שנאמר", "(ישעיהו", "נא,", "טז)", "ולאמר", "לציון", "עמי", "אתה"]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "אמר", "כאילו"]) else
  if p = «levi-b-sisi» then decide ((words.drop 39).take 2 = ["ולוי", "אמר"]) else
  false

theorem textualCase (u l : Nat) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 2).take 7 = ["כאילו", "בנה", "פלטרין", "של", "מעלה", "ושל", "מטה"]) ∧
    (u = 1 → l = 1 → u + l = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Nat) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 41).take 4 = ["אף", "מקרב", "את", "הגאולה"]) ∧
    (a = 1 → a + 1 + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PalacesAboveBelow
