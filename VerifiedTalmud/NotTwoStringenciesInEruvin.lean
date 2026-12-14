import VerifiedTalmud.Catalog
/-! 71b:8–9. Count the ruling reported by Rav Yehuda and the one reported by Rav Beruna. Each flag records adopting one of the two stringent positions. The answer to Abaye’s challenge excludes holding both. -/
namespace Talmud.NotTwoStringenciesInEruvin
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דאמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר\"מ", "ואמר", "רב", "ברונא", "אמר", "רב", "הלכה", "כר\"א", "בן", "תדאי", "מ\"ט", "לאו", "משום", "דחד", "טעמא", "הוא"]
def paragraph9 : List String := ["א\"ל", "אביי", "ואי", "חד", "טעמא", "תרתי", "הילכתא", "למה", "לי", "הא", "קמ\"ל", "דלא", "עבדינן", "כתרי", "חומרי", "בעירובין"]

def words : List String := paragraph8 ++ paragraph9
abbrev adopted (first second : Bool) := !(first && second)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 7).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rav-berona» then decide ((words.drop 15).take 1 = ["ברונא"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["אביי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 5 = ["ואמר", "רב", "ברונא", "אמר", "רב"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 39).take 5 = ["דלא", "עבדינן", "כתרי", "חומרי", "בעירובין"]) ∧
    (adopted a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NotTwoStringenciesInEruvin
