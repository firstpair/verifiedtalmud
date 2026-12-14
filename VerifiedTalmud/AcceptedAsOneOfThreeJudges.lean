import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23b:1–3. The litigant accepted him as one judge alongside two fit judges, not as the sole judge. The first flag marks the Rabbis’ view; the second marks a judge fit for others, as a father is and a single witness counted as two is not. Rabbi Meir, written in the next paragraph by abbreviation, is not named here. -/
namespace Talmud.AcceptedAsOneOfThreeJudges
open Catalog

def paragraph1 : List String := ["ואמר", "רב", "דימי", "בריה", "דרב", "נחמן", "בריה", "דרב", "יוסף", "כגון", "דקבליה", "עליה", "בחד"]
def paragraph2 : List String := ["צריכא", "דאי", "תנא", "אבא", "ואביך", "בהא", "קאמרי", "רבנן", "דלא", "מצי", "הדר", "ביה", "משום", "דאבא", "ואביך", "חזו", "לעלמא", "אבל", "חד", "כבי", "תרי", "דלעלמא", "לא", "חזי", "אימא", "מודו", "ליה", "לר\"מ"]
def paragraph3 : List String := ["ואי", "אשמעינן", "בהא", "בהא", "קאמר", "ר\"מ", "אבל", "בההיא", "אימא", "מודו", "להו", "לרבנן", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev validCourt (fit accepted : Nat) := decide (fit + accepted = 3) && decide (2 ≤ fit)
abbrev canRetract (rabbisView fitForOthers : Bool) := !rabbisView || !fitForOthers

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-rav-nahman-b-rav-yosef» then decide ((words.drop 1).take 8 = ["רב", "דימי", "בריה", "דרב", "נחמן", "בריה", "דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi-b-rav-nahman-b-rav-yosef» = true ∧
     (words.drop 9).take 4 = ["כגון", "דקבליה", "עליה", "בחד"]) ∧
    (validCourt 2 1 = true ∧ validCourt 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi-b-rav-nahman-b-rav-yosef» = true ∧
     (words.drop 25).take 5 = ["משום", "דאבא", "ואביך", "חזו", "לעלמא"]) ∧
    (canRetract true true = false ∧ canRetract true false = true ∧ canRetract false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcceptedAsOneOfThreeJudges
