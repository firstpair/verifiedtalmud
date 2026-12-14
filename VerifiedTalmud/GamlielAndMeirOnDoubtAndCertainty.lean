import VerifiedTalmud.Catalog
/-! 18a:10–12. The first flag marks rulings by the same Sage, the second rulings that oppose each other. Rabbi Meir is concerned even with a doubt and Rabban Gamliel not even with a certainty, so the opposition between them is no contradiction. The answer is addressed to Abaye by Rabba, who is not named in this Hebrew. Both Sages are abbreviated here and spelled out earlier in the paragraph. The first flag marks that she refused the marriage, the second that she has grown up. If she has not refused, she waits until she grows up. -/
namespace Talmud.GamlielAndMeirOnDoubtAndCertainty
open Catalog

def paragraph10 : List String := ["ואי", "אין", "זיקה", "תיבטל", "דהא", "ר\"ג", "אמר", "אין", "זיקה", "ומותר", "לבטל", "מצות", "יבמין"]
def paragraph11 : List String := ["דתנן", "ר\"ג", "אומר", "אם", "מאנה", "מאנה", "ואם", "לא", "מאנה", "תמתין", "עד", "שתגדיל", "ותצא", "הלזו", "משום", "אחות", "אשה"]
def paragraph12 : List String := ["אמר", "ליה", "דרבן", "גמליאל", "אדרבי", "מאיר", "קרמית", "לא", "הכי", "קאמרינן", "ר\"מ", "חייש", "אפי'", "לספיקא", "ר\"ג", "אפילו", "לודאי", "לא", "חייש", "דלמא", "מאן", "דלא", "חייש", "אפי'", "לודאי", "לא", "חייש", "ומאן", "דחייש", "אפי'", "לספיקא", "חייש"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev raisesContradiction (sameSage opposingRulings : Bool) := sameSage && opposingRulings
abbrev mustWait (refused grownUp : Bool) := !refused && !grownUp

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 32).take 3 = ["דרבן", "גמליאל", "אדרבי"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 3 = ["אדרבי", "מאיר", "קרמית"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 7 = ["אמר", "ליה", "דרבן", "גמליאל", "אדרבי", "מאיר", "קרמית"]) ∧
    (raisesContradiction false o = false ∧ raisesContradiction true true = true ∧ raisesContradiction s false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (g r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 9 = ["אם", "מאנה", "מאנה", "ואם", "לא", "מאנה", "תמתין", "עד", "שתגדיל"]) ∧
    (mustWait false false = true ∧ mustWait true g = false ∧ mustWait r true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.GamlielAndMeirOnDoubtAndCertainty
