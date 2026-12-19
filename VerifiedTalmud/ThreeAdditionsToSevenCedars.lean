import VerifiedTalmud.Catalog
/-! 81a:1. Take Rav Dimi’s point of departure as seven kinds. Each version supplies three further names and glosses, without a claim about modern botanical identity. Compare ordered name and gloss pairs. Both of the first two entries differ. The final identification of almugim as kasita agrees exactly. -/
namespace Talmud.ThreeAdditionsToSevenCedars
open Catalog

def words : List String := ["כסיתא", "איכא", "דאמרי", "ערונים", "ערמונים", "אלמוגים", "ערונים", "ערי", "ערמונים", "דולבי", "אלמוגים", "כסיתא:"]

def context80bp18 : List String := ["הני", "ז'", "הוי", "כי", "אתא", "רב", "דימי", "אמר", "הוסיפו", "עליהן", "אלונים", "אלמונים", "אלמוגים", "אלונים", "בוטני", "אלמונים", "בלוטי", "אלמוגים"]
def additions (other : Bool) := if other then
  [("ערונים","ערי"),("ערמונים","דולבי"),("אלמוגים","כסיתא")]
  else [("אלונים","בוטני"),("אלמונים","בלוטי"),("אלמוגים","כסיתא")]
def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context80bp18.drop 5).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 0).take 1 = ["כסיתא"] ∧
     (words.drop 1).take 5 = ["איכא", "דאמרי", "ערונים", "ערמונים", "אלמוגים"]) ∧
    (((context80bp18.drop 0).take 3 = ["הני", "ז'", "הוי"] ∧ (context80bp18.drop 13).take 5 = ["אלונים", "בוטני", "אלמונים", "בלוטי", "אלמוגים"]) ∧ (7 + (additions o).length = 10)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 6).take 6 = ["ערונים", "ערי", "ערמונים", "דולבי", "אלמוגים", "כסיתא:"]) ∧
    (((context80bp18.drop 0).take 3 = ["הני", "ז'", "הוי"] ∧ (context80bp18.drop 13).take 5 = ["אלונים", "בוטני", "אלמונים", "בלוטי", "אלמוגים"]) ∧ ((additions true)[0]? ≠ (additions false)[0]? ∧ (additions true)[1]? ≠ (additions false)[1]? ∧ (additions true).drop 2 = (additions false).drop 2 ∧ (additions true).drop 2 = [("אלמוגים","כסיתא")])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeAdditionsToSevenCedars
