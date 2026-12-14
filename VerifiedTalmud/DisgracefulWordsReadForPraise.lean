import VerifiedTalmud.Catalog
/-! 25b:15–16. The flag marks a word whose coarseness disgraces idolatry. Ordinary cases are read with a gentler substitute. He reads the word for latrines as it is, because the disgrace falls on idolatry. -/
namespace Talmud.DisgracefulWordsReadForPraise
open Catalog

def paragraph15 : List String := ["ת\"ר", "כל", "המקראות", "הכתובין", "בתורה", "לגנאי", "קורין", "אותן", "לשבח", "כגון", "(דברים", "כח,", "ל)", "ישגלנה", "ישכבנה", "(דברים", "כח,", "כז)", "בעפולים", "בטחורים", "(מלכים", "ב", "ו,", "כה)", "חריונים", "דביונים", "(מלכים", "ב", "יח,", "כז)", "לאכול", "את", "חוריהם", "ולשתות", "את", "מימי", "שיניהם", "לאכול", "את", "צואתם", "ולשתות", "את", "מימי", "רגליהם"]
def paragraph16 : List String := ["(מלכים", "ב", "י,", "כז)", "למחראות", "למוצאות", "ר'", "יהושע", "בן", "קרחה", "אומר", "למחראות", "כשמן", "מפני", "שהוא", "גנאי", "לעבודת", "כוכבים"]

def words : List String := paragraph15 ++ paragraph16
abbrev readAsWritten (idolDisgrace : Bool) := idolDisgrace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 51).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 1).take 8 = ["כל", "המקראות", "הכתובין", "בתורה", "לגנאי", "קורין", "אותן", "לשבח"]) ∧
    (readAsWritten false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 55).take 7 = ["למחראות", "כשמן", "מפני", "שהוא", "גנאי", "לעבודת", "כוכבים"]) ∧
    (readAsWritten d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DisgracefulWordsReadForPraise
