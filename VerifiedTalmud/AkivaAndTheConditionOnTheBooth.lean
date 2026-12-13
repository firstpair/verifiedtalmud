import VerifiedTalmud.Catalog
/-! 30b:8–10. The resolution distinguishes an ordinary booth from the one used to fulfill the festival command. For the question at issue, a stipulation distinguishes the two cases precisely when one was actually made. Rav Sheshet reports Rabbi Akiva’s seven-day restriction. For any festival day numbered from one through seven the number of days already completed and the days still covered including today sum to seven. The last day still has one covered day. -/
namespace Talmud.AkivaAndTheConditionOnTheBooth
open Catalog

def paragraph8 : List String := ["ושוין", "בסוכת", "החג", "בחג", "שהיא", "אסורה", "ואם", "התנה", "עליה", "הכל", "לפי", "תנאו:", "ומי", "מהני", "בה", "תנאי"]
def paragraph9 : List String := ["והאמר", "רב", "ששת", "משום", "ר'", "עקיבא", "מנין", "לעצי", "סוכה", "שאסורין", "כל", "שבעה", "שנאמר", "(ויקרא", "כג,", "לד)", "חג", "הסוכות", "שבעת", "ימים", "לה'", "ותניא", "ר'", "יהודה", "בן", "בתירא", "אומר", "מנין", "שכשם", "שחל", "שם", "שמים", "על", "החגיגה", "כך", "חל", "שם", "שמים", "על", "הסוכה", "ת\"ל", "חג", "הסוכות", "שבעת", "ימים", "לה'", "מה", "חג", "לה'", "אף", "סוכה", "לה'"]
def paragraph10 : List String := ["אמר", "רב", "מנשיא", "בריה", "דרבא", "סיפא", "אתאן", "לסוכה", "דעלמא", "אבל", "סוכה", "דמצוה", "לא", "מהני", "בה", "תנאה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def effective (festival stipulated : Bool) := stipulated && !festival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 21).take 1 = ["עקיבא"]) else
  if p = «rav-sheshet» then decide ((words.drop 17).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 6 = ["ואם", "התנה", "עליה", "הכל", "לפי", "תנאו:"] ∧
     (words.drop 77).take 7 = ["אבל", "סוכה", "דמצוה", "לא", "מהני", "בה", "תנאה"]) ∧
    (effective true s ≠ effective false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 6 = ["מנין", "לעצי", "סוכה", "שאסורין", "כל", "שבעה"] ∧
     (words.drop 32).take 4 = ["חג", "הסוכות", "שבעת", "ימים"]) ∧
    (1 ≤ d → d ≤ 7 → d-1 + (8-d) = 7 ∧ (8-d = 1 ↔ d = 7)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivaAndTheConditionOnTheBooth
