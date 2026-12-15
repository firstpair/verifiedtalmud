import VerifiedTalmud.Catalog
/-! 59a:5–8. Two, says Rabbi Yishmael; one said “with my hand” and one “with my foot”. Direction 0 is downward and 1 upward; the flag marks the sprinkling directly in front of him. In Rabbi Meir’s report all are downward except the diagonal; in Rabbi Yehuda’s all are upward except the one directly in front. -/
namespace Talmud.TwoHighPriestsOfTheFirstTemple
open Catalog

def paragraph5 : List String := ["תניא", "אמר", "ר'", "ישמעאל", "שני", "כהנים", "גדולים", "נשתיירו", "במקדש", "ראשון", "זה", "אומר", "בידי", "הקפתי", "וזה", "אומר", "ברגלי", "הקפתי", "זה", "נותן", "טעם", "לדבריו", "וזה", "נותן", "טעם", "לדבריו"]
def paragraph6 : List String := ["זה", "נותן", "טעם", "לדבריו", "סביב", "דמזבח", "פנימי", "כסביב", "דמזבח", "החיצון", "וזה", "נותן", "טעם", "לדבריו", "כוליה", "מזבח", "פנימי", "במקום", "חדא", "קרן", "דחיצון", "קאי"]
def paragraph7 : List String := ["רבי", "אליעזר", "אומר", "במקומו", "היה", "עומד", "ומחטא", "מתניתין", "מני", "ר'", "יהודה", "היא", "דתניא", "ר'", "מאיר", "אומר", "רבי", "אליעזר", "אומר", "במקומו", "עומד", "ומחטא", "ועל", "כולן", "היה", "נותן", "ממעלה", "למטה", "חוץ", "מאותה", "שבאלכסון", "שנותן", "ממטה", "למעלה"]
def paragraph8 : List String := ["רבי", "יהודה", "אומר", "ר'", "אליעזר", "אומר", "במקומו", "עומד", "ומחטא", "ועל", "כולן", "הוא", "נותן", "מלמטה", "למעלה", "חוץ", "מזו", "שהיתה", "לפניו", "ממש", "שנותן", "ממעלה", "למטה", "כי", "היכי", "דלא", "ניתווסן", "מאניה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev survivors (hand foot : Nat) : Nat := hand + foot
abbrev direction (reporter : Person) (facing : Bool) : Nat := if reporter = «rabbi-meir» then (if facing then 0 else 1) else (if facing then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  if p = «rabbi-meir» then decide ((words.drop 61).take 2 = ["ר'", "מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 48).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 82).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["שני", "כהנים", "גדולים", "נשתיירו", "במקדש"]) ∧
    (survivors 1 1 = 2 ∧ direction «rabbi-meir» true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 97).take 5 = ["חוץ", "מזו", "שהיתה", "לפניו", "ממש"]) ∧
    (direction «rabbi-yehudah-b-ilai» f = (if f then 1 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoHighPriestsOfTheFirstTemple
