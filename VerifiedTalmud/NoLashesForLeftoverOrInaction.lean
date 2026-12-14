import VerifiedTalmud.Catalog
/-! 83a:1–2. The flags mark a prohibition and a positive mitzva following it. Rabbi Yehuda: a prohibition remedied by a positive mitzva carries no lashes. The flags mark a prohibition and an action in its violation. Leaving over involves no action, so there are no lashes. Plain Rabbi Yaakov is taken to be Rabbi Yaakov ben Korshai, as the catalog identifies him. -/
namespace Talmud.NoLashesForLeftoverOrInaction
open Catalog

def paragraph1 : List String := ["בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקין", "עליו", "דברי", "ר'", "יהודה"]
def paragraph2 : List String := ["רבי", "יעקב", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דה\"ל", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]

def words : List String := paragraph1 ++ paragraph2
abbrev flogged (prohibition positiveFollows : Bool) := prohibition && !positiveFollows
abbrev floggedJacob (prohibition hasAction : Bool) := prohibition && hasAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 14).take 2 = ["רבי", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 0).take 7 = ["בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה"]) ∧
    (flogged true true = false ∧ flogged true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 29).take 8 = ["וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (floggedJacob true false = false ∧ floggedJacob p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NoLashesForLeftoverOrInaction
