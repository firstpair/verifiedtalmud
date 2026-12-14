import VerifiedTalmud.Catalog
/-! 91a:10–11. The first flag marks a single person, the second the ability to eat the required amount. Rabbi Yose looks only at the second. Rabbi Yehuda is modeled as excluding a single person and nothing else. The two rulings part for a single person who can eat and for a group that cannot. -/
namespace Talmud.PaschalForOneDispute
open Catalog

def paragraph10 : List String := ["גמ׳", "ת\"ר", "מנין", "שאין", "שוחטין", "את", "הפסח", "על", "היחיד", "ת\"ל", "(דברים", "טז,", "ה)", "לא", "תוכל", "לזבוח", "את", "הפסח", "באחד", "דברי", "ר'", "יהודה", "ורבי", "יוסי", "אומר", "יחיד", "ויכול", "לאכלו", "שוחטין", "עליו", "עשרה", "ואין", "יכולין", "לאכלו", "אין", "שוחטין", "עליהן"]
def paragraph11 : List String := ["ורבי", "יוסי", "האי", "באחד", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדר\"ש", "דתניא", "ר\"ש", "אומר", "מניין", "לזובח", "את", "פסחו", "בבמת", "יחיד", "בשעת", "איסור", "הבמות", "שהוא", "בלא", "תעשה"]

def words : List String := paragraph10 ++ paragraph11
abbrev yehudaAllows (single : Bool) := !single
abbrev yoseAllows (_single canEat : Bool) := canEat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 1 = ["יוסי"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 5 = ["יחיד", "ויכול", "לאכלו", "שוחטין", "עליו"] ∧
     (words.drop 30).take 7 = ["עשרה", "ואין", "יכולין", "לאכלו", "אין", "שוחטין", "עליהן"]) ∧
    (yoseAllows s c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 7 = ["ורבי", "יוסי", "האי", "באחד", "מאי", "עביד", "ליה"]) ∧
    (yehudaAllows s ≠ yoseAllows s c ↔ s = c) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.PaschalForOneDispute
