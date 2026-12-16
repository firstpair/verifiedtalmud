import VerifiedTalmud.Catalog
/-! 23b:10–12. The pair records restriction before and after burial on Shabbat. The first alternative allows the presence of the deceased to explain the earlier restriction by itself. The later rule may be the same for both speakers. Assign either common later outcome while keeping the opposed earlier rulings. This establishes the limits of the inference. -/
namespace Talmud.TwoStagesOfMourningAndTheProposedDispute
open Catalog

def paragraph10 : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמר", "סבר", "יש", "אבילות", "בשבת", "ומר", "סבר", "אין", "אבילות", "בשבת"]
def paragraph11 : List String := ["ממאי", "דלמא", "עד", "כאן", "לא", "קאמר", "תנא", "קמא", "התם", "אלא", "משום", "דמתו", "מוטל", "לפניו", "אבל", "הכא", "דאין", "מתו", "מוטל", "לפניו", "לא"]
def paragraph12 : List String := ["וע\"כ", "לא", "קאמר", "ר\"ג", "התם", "דאכתי", "לא", "חל", "אבילות", "עליה", "אבל", "הכא", "דחל", "אבילות", "עליה", "הכי", "נמי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev matches128 (earlier later : Bool) := (earlier,later)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 39).take 1 = ["ר\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 5).take 10 = ["דמר", "סבר", "יש", "אבילות", "בשבת", "ומר", "סבר", "אין", "אבילות", "בשבת"] ∧
     (words.drop 25).take 4 = ["משום", "דמתו", "מוטל", "לפניו"]) ∧
    ((matches128 true false).1 = true ∧ (matches128 true false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 36).take 10 = ["וע\"כ", "לא", "קאמר", "ר\"ג", "התם", "דאכתי", "לא", "חל", "אבילות", "עליה"] ∧
     (words.drop 46).take 7 = ["אבל", "הכא", "דחל", "אבילות", "עליה", "הכי", "נמי"]) ∧
    ((matches128 true l).1 ≠ (matches128 false l).1 ∧ (matches128 true l).2 = (matches128 false l).2) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoStagesOfMourningAndTheProposedDispute
