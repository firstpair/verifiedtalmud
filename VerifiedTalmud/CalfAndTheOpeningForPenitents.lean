import VerifiedTalmud.Catalog
/-! 4b:17–19. The flags mark one who sinned and one who repents. A true flag would mark that the act suited the doer. The statement denies it for both. -/
namespace Talmud.CalfAndTheOpeningForPenitents
open Catalog

def paragraph17 : List String := ["וא\"ר", "יהושע", "בן", "לוי", "לא", "עשו", "ישראל", "את", "העגל", "אלא", "ליתן", "פתחון", "פה", "לבעלי", "תשובה", "שנאמר", "(דברים", "ה,", "כו)", "מי", "יתן", "והיה", "לבבם", "זה", "להם", "ליראה", "אותי", "כל", "הימים", "וגו'"]
def paragraph18 : List String := ["והיינו", "דא\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יוחאי", "לא", "דוד", "ראוי", "לאותו", "מעשה", "ולא", "ישראל", "ראוין", "לאותו", "מעשה", "לא", "דוד", "ראוי", "לאותו", "מעשה", "דכתיב", "(תהלים", "קט,", "כב)", "ולבי", "חלל", "בקרבי"]
def paragraph19 : List String := ["ולא", "ישראל", "ראוין", "לאותו", "מעשה", "דכתיב", "מי", "יתן", "והיה", "לבבם", "זה", "להם", "ליראה", "אותי", "כל", "הימים", "אלא", "למה", "עשו"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev opening (sinned repents : Bool) := sinned && repents
abbrev bothUnfit (davidFit israelFit : Bool) := !davidFit && !israelFit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 5 = ["יהושע", "בן", "לוי", "לא", "עשו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 4 = ["בן", "יוחאי", "לא", "דוד"]) else
  if p = «king-david» then decide ((words.drop 37).take 3 = ["לא", "דוד", "ראוי"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 4).take 11 = ["לא", "עשו", "ישראל", "את", "העגל", "אלא", "ליתן", "פתחון", "פה", "לבעלי", "תשובה"]) ∧
    (opening s r = true ↔ (s = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (d i : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 37).take 10 = ["לא", "דוד", "ראוי", "לאותו", "מעשה", "ולא", "ישראל", "ראוין", "לאותו", "מעשה"]) ∧
    (bothUnfit d i = true ↔ (d = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.CalfAndTheOpeningForPenitents
