import VerifiedTalmud.Catalog
/-! 67a:20–23. The flags mark an analogy from identical wording, one between like subjects, and the view of Rabbi Akiva. Rabbi Yose prefers the identical wording, which leads to the sword. Rabbi Akiva compares Israelites with Israelites, for whom the Torah gave many death penalties, and reaches stoning; for him the subject decides. -/
namespace Talmud.SwordOrStoningForTheSorceress
open Catalog

def paragraph20 : List String := ["מיתתן", "במה", "רבי", "יוסי", "הגלילי", "אומר", "נאמר", "כאן", "(שמות", "כב,", "יז)", "מכשפה", "לא", "תחיה", "ונאמר", "להלן", "(דברים", "כ,", "טז)", "לא", "תחיה", "כל", "נשמה", "מה", "להלן", "בסייף", "אף", "כאן", "בסייף"]
def paragraph21 : List String := ["ר'", "עקיבא", "אומר", "נאמר", "כאן", "מכשפה", "לא", "תחיה", "ונאמר", "להלן", "(שמות", "יט,", "יג)", "אם", "בהמה", "אם", "איש", "לא", "יחיה", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]
def paragraph22 : List String := ["אמר", "לו", "ר'", "יוסי", "אני", "דנתי", "לא", "תחיה", "מלא", "תחיה", "ואתה", "דנת", "לא", "תחיה", "מלא", "יחיה"]
def paragraph23 : List String := ["אמר", "לו", "רבי", "עקיבא", "אני", "דנתי", "ישראל", "מישראל", "שריבה", "בהן", "הכתוב", "מיתות", "הרבה", "ואתה", "דנת", "ישראל", "מעובדי", "כוכבים", "שלא", "ריבה", "בהן", "הכתוב", "אלא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
abbrev chosenAnalogy (sameWording sameSubject akiva : Bool) := if akiva then sameSubject else sameWording

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 4 = ["רבי", "יוסי", "הגלילי", "אומר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 70).take 4 = ["אמר", "לו", "רבי", "עקיבא"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 58).take 6 = ["אני", "דנתי", "לא", "תחיה", "מלא", "תחיה"]) ∧
    (chosenAnalogy w s false = w ∧ chosenAnalogy true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 74).take 4 = ["אני", "דנתי", "ישראל", "מישראל"]) ∧
    (chosenAnalogy w s true = s ∧ chosenAnalogy false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.SwordOrStoningForTheSorceress
