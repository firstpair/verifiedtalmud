import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43a:6. Rabbi Yose son of Rabbi Yehuda rejects Job’s survival as ordinary evidence.
MODEL: Model the accompanying kidney argument conditionally. If survival with that injury requires a miracle, the same survival cannot be an ordinary counterexample from the gallbladder. No biological claim is made.
-/
namespace Talmud.JobExceptionArgument
open Catalog

def test (v w : Person) (s k m : Prop) := v=«rabbi-yose-b-yehudah» ∧ w=«job-of-uz» ∧ ((s ∧ k → m))

def attribution6 : List String := ["ואמר", "רבי", "יצחק", "בר'", "יוסף", "אמר", "רבי", "יוחנן", "מאי", "אהדרו", "ליה", "חבריה", "לר'", "יוסי", "בר'", "יהודה", "(איוב", "טז,", "יג)", "ישפוך", "לארץ", "מררתי", "ועדיין", "איוב", "קיים", "אמר", "להם", "אין", "מזכירין", "מעשה", "נסים", "דאי", "לא", "תימא", "הכי", "(איוב", "טז,", "יג)", "יפלח", "כליותי", "ולא", "יחמול", "מי", "קא", "חיי", "אלא", "ניסא", "שאני", "דכתיב", "(איוב", "ב,", "ו)", "רק", "את", "נפשו", "שמור", "הכא", "נמי", "ניסא", "שאני"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((attribution6.drop 1).take 4 = ["רבי", "יצחק", "בר'", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «book-of-job» then decide ((attribution6.drop 49).take 2 = ["(איוב", "ב,"]) else
  false

theorem criterion (s k m : Prop) (h : test «rabbi-yose-b-yehudah» «job-of-uz» s k m) (q : s ∧ ¬m) :
    (participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «book-of-job» = true) ∧
    (¬k ∧ ¬test «rabbi-yose-b-yehudah» «job-of-uz» s True m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-yehudah»,«job-of-uz»] at * <;> grind

theorem boundary (k m : Prop) :
    (participant «rav-yitzhak-b-yosef» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «book-of-job» = true) ∧
    (test «rabbi-yose-b-yehudah» «job-of-uz» True k m ∧ ¬test «rabbi-yose-b-yehudah» «job-of-uz» True k False ↔ k ∧ m) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-yehudah»,«job-of-uz»] at * <;> grind

end Talmud.JobExceptionArgument
