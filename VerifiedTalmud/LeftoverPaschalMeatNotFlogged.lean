import VerifiedTalmud.Catalog
/-! 91a:7–8. The flags mark a prohibition followed by a positive command and a prohibition violated without an action. For Rabbi Yehuda the positive command to burn the leftovers removes the lashes. Rabbi Yaakov says leaving over is a prohibition involving no action, for which there are no lashes; a prohibition with an action and no remedying command would be punished. Rabbi Yaakov of the baraita is identified with Rabbi Yaakov ben Korshai, the catalog’s plain Rabbi Yaakov. -/
namespace Talmud.LeftoverPaschalMeatNotFlogged
open Catalog

def paragraph7 : List String := ["דתניא", "(שמות", "יב,", "י)", "לא", "תותירו", "ממנו", "עד", "בקר", "וגו'", "בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקין", "עליו", "דברי", "ר'", "יהודה"]
def paragraph8 : List String := ["רבי", "יעקב", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דהוה", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]

def words : List String := paragraph7 ++ paragraph8
abbrev flogged (positiveAfter noAction : Bool) := !positiveAfter && !noAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["דברי", "ר'", "יהודה"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 24).take 3 = ["רבי", "יעקב", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 10).take 7 = ["בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה"]) ∧
    (flogged true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 34).take 5 = ["דהוה", "לאו", "שאין", "בו", "מעשה"]) ∧
    (flogged false true = false ∧ flogged false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftoverPaschalMeatNotFlogged
