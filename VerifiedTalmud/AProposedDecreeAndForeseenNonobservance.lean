import VerifiedTalmud.Catalog
/-! 60b:20–21. Treat births in the next generation as a count and isolate the hypothetical effect on Abraham’s descendants. Model only the passage’s distinction between unwitting and knowing nonobservance, assuming the participants otherwise lack notice. -/
namespace Talmud.AProposedDecreeAndForeseenNonobservance
open Catalog

def paragraph20 : List String := ["ומיום", "שפשטה", "מלכות", "הרשעה", "שגוזרת", "עלינו", "גזירות", "רעות", "וקשות", "ומבטלת", "ממנו", "תורה", "ומצות", "ואין", "מנחת", "אותנו", "ליכנס", "לשבוע", "הבן", "ואמרי", "לה", "לישוע", "הבן", "דין", "הוא", "שנגזור", "על", "עצמנו", "שלא", "לישא", "אשה", "ולהוליד", "בנים", "ונמצא", "זרעו", "של", "אברהם", "אבינו", "כלה", "מאליו"]
def paragraph21 : List String := ["אלא", "הנח", "להם", "לישראל", "מוטב", "שיהיו", "שוגגין", "ואל", "יהיו", "מזידין:"]

def words : List String := paragraph20 ++ paragraph21
abbrev nextGeneration (births : Nat) (universal : Bool) := if universal then 0 else births
abbrev intentional (continues informed : Bool) := continues && informed

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 36).take 1 = ["אברהם"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abraham» = true ∧
     (words.drop 28).take 5 = ["שלא", "לישא", "אשה", "ולהוליד", "בנים"] ∧
     (words.drop 33).take 7 = ["ונמצא", "זרעו", "של", "אברהם", "אבינו", "כלה", "מאליו"]) ∧
    (0 < n → nextGeneration n true < nextGeneration n false) := by
  refine ⟨by decide, ?_⟩
  simp [nextGeneration]

theorem consequence (c : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 40).take 10 = ["אלא", "הנח", "להם", "לישראל", "מוטב", "שיהיו", "שוגגין", "ואל", "יהיו", "מזידין:"]) ∧
    (intentional c true ≠ intentional c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AProposedDecreeAndForeseenNonobservance
