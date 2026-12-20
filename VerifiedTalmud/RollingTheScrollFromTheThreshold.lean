import VerifiedTalmud.Catalog
/-! 97b:18, 97b:21. Assume one end is still held. Model the comparison with Rabbi Yehuda and Rabbi Shimon on the roof by separating actual contact with the ground from even a tiny remaining gap. For the proposed private threshold facing a public area, the concern is a further drop. The continuation invokes Rabbi Shimon for suspending a rabbinic restriction in this setting. No permission to carry a fully dropped scroll is inferred. -/
namespace Talmud.RollingTheScrollFromTheThreshold
open Catalog

def paragraph18 : List String := ["מתני׳", "היה", "קורא", "בספר", "על", "האיסקופה", "ונתגלגל", "הספר", "מידו", "גוללו", "אצלו"]
def paragraph21 : List String := ["גמ׳", "האי", "איסקופה", "ה\"ד", "אילימא", "איסקופה", "רשות", "היחיד", "וקמה", "רשות", "הרבים", "ולא", "גזרינן", "דילמא", "נפיל", "ואתי", "לאתויי"]
def context97bp20 : List String := ["רבי", "יהודה", "אומר", "אפילו", "אין", "מסולק", "מן", "הארץ", "אלא", "כמלא", "מחט", "גוללו", "אצלו", "ר'", "שמעון", "אומר", "אפילו", "בארץ", "עצמו", "גוללו", "אצלו", "שאין", "לך", "דבר", "משום", "שבות", "עומד", "בפני", "כתבי", "הקודש:"]
def context98ap1 : List String := ["מני", "ר\"ש", "היא", "דאמר", "כל", "דבר", "שהוא", "משום", "שבות", "אינו", "עומד", "בפני", "כתבי", "הקודש", "אימא", "סיפא", "רבי", "יהודה", "אומר", "אפילו", "אין", "מסולק", "מן", "הארץ", "אלא", "מלא", "החוט", "גוללו", "אצלו", "רבי", "שמעון", "אומר", "אפילו", "בארץ", "עצמה", "גוללו", "אצלו"]
def words : List String := paragraph18 ++ paragraph21

def roll (holds onGround suspendDecree : Bool) :=
  holds && (!onGround || suspendDecree)
def worry (dropPossible suspendDecree : Bool) := dropPossible && !suspendDecree

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context97bp20.drop 14).take 2 = ["שמעון", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context97bp20.drop 1).take 2 = ["יהודה", "אומר"]) else
  false

theorem held (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 10 = ["היה", "קורא", "בספר", "על", "האיסקופה", "ונתגלגל", "הספר", "מידו", "גוללו", "אצלו"]) ∧
    (roll true g false ≠ roll true g true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem furtherDrop (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context98ap1.drop 0).take 3 = ["מני", "ר\"ש", "היא"] ∧
     (context98ap1.drop 4).take 10 = ["כל", "דבר", "שהוא", "משום", "שבות", "אינו", "עומד", "בפני", "כתבי", "הקודש"] ∧
     (words.drop 15).take 7 = ["אילימא", "איסקופה", "רשות", "היחיד", "וקמה", "רשות", "הרבים"] ∧
     (words.drop 22).take 6 = ["ולא", "גזרינן", "דילמא", "נפיל", "ואתי", "לאתויי"]) ∧
    (worry d true = false ∧ worry d false = d ∧ roll false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RollingTheScrollFromTheThreshold
