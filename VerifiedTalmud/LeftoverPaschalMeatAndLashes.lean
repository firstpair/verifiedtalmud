import VerifiedTalmud.Catalog
/-! 4b:9–10. The flags mark Rabbi Yehuda’s view, a prohibition followed by a positive command, and an act; for him the positive command of burning removes the lashes, whether or not an act is involved. For Rabbi Yaakov (first flag false) the reason is that leaving meat over involves no act; the second flag then does not matter. Plain Rabbi Yaakov of a baraita is taken as Rabbi Yaakov ben Korshai. -/
namespace Talmud.LeftoverPaschalMeatAndLashes
open Catalog

def paragraph9 : List String := ["כתנאי", "(שמות", "יב,", "י)", "לא", "ישאירו", "ממנו", "עד", "בקר", "בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקין", "עליו", "דברי", "רבי", "יהודה"]
def paragraph10 : List String := ["רבי", "יעקב", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "דהוה", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו", "מכלל", "דרבי", "יהודה", "סבר", "לוקין", "עליו"]

def words : List String := paragraph9 ++ paragraph10
abbrev flogged (followsYehuda rectifiable involvesAction : Bool) := if followsYehuda then !rectifiable else involvesAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 23).take 3 = ["רבי", "יעקב", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 9).take 11 = ["בא", "הכתוב", "ליתן", "עשה", "אחר", "לא", "תעשה", "לומר", "שאין", "לוקין", "עליו"]) ∧
    (flogged true true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 38).take 8 = ["וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (flogged false r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LeftoverPaschalMeatAndLashes
