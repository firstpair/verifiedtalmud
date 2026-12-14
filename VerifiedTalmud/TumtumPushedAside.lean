import VerifiedTalmud.Catalog
/-! 140b:5–8. Count in dinars: a maneh is one hundred. Abaye says he has nothing, Rava that he has a share. -/
namespace Talmud.TumtumPushedAside
open Catalog

def paragraph5 : List String := ["האומר", "אם", "תלד", "אשתי", "זכר", "יטול", "מנה", "ילדה", "זכר", "יטול", "מנה", "נקבה", "מאתים", "ילדה", "נקבה", "נוטלת", "מאתים"]
def paragraph6 : List String := ["אם", "זכר", "מנה", "אם", "נקבה", "מאתים", "וילדה", "זכר", "ונקבה", "זכר", "נוטל", "מנה", "נקבה", "נוטלת", "מאתים", "ילדה", "טומטום", "אינו", "נוטל", "אם", "אמר", "כל", "מה", "שתלד", "אשתי", "יטול", "ה\"ז", "יטול", "ואם", "אין", "שם", "יורש", "אלא", "הוא", "יורש", "את", "הכל:"]
def paragraph7 : List String := ["גמ׳", "דוחין", "אותו", "ושקיל", "כבת", "הא", "קתני", "סיפא", "ילדה", "טומטום", "אינו", "נוטל", "אמר", "אביי", "דוחין", "אותו", "ואין", "לו"]
def paragraph8 : List String := ["ורבא", "אמר", "דוחין", "אותו", "ויש", "לו", "וסיפא", "אתאן", "לרבן", "שמעון", "בן", "גמליאל", "(דתניא)", "ילדה", "טומטום", "ואנדרוגינוס", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אין", "קדושה", "חלה", "עליהן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev receives (followRava : Bool) := followRava

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 66).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 72).take 2 = ["ורבא", "אמר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 88).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (son daughter : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 6 = ["זכר", "נוטל", "מנה", "נקבה", "נוטלת", "מאתים"]) ∧
    (son = 100 → daughter = 200 → son + daughter = 300) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 68).take 4 = ["דוחין", "אותו", "ואין", "לו"] ∧
     (words.drop 74).take 4 = ["דוחין", "אותו", "ויש", "לו"]) ∧
    (a = false → b = true → receives a ≠ receives b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TumtumPushedAside
