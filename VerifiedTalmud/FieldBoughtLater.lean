import VerifiedTalmud.Catalog
/-! 93a:7. The flags record that the speaker later bought the field and that he had said “from now.” The passage cites the ruling to show that Rav allows a transfer of what has not yet come into one’s possession. -/
namespace Talmud.FieldBoughtLater
open Catalog

def words : List String := ["רב", "דאמר", "רב", "הונא", "אמר", "רב", "האומר", "לחברו", "שדה", "זו", "שאני", "לוקח", "לכשאקחנה", "קנויה", "לך", "מעכשיו", "קנה"]

abbrev acquired (boughtLater saidFromNow : Bool) := boughtLater && saidFromNow
def tradent (first : Bool) : Person := if first then «rav-huna» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 4).take 3 = ["אמר", "רב", "האומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 5 = ["לכשאקחנה", "קנויה", "לך", "מעכשיו", "קנה"]) ∧
    (acquired b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["שדה", "זו", "שאני", "לוקח"]) ∧
    (tradent true = «rav-huna» ∧ tradent false = «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldBoughtLater
