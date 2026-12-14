import VerifiedTalmud.Catalog
/-! 52b:3–5. A true flag means he certainly made no eruv. The rejected reading limits the donkey and camel driver status to a doubt. On the accepted reading the status applies even when it is certain that no eruv was made. -/
namespace Talmud.CertainlyNoEruv
open Catalog

def paragraph3 : List String := ["ר\"מ", "אומר", "כל", "שיכול", "לערב", "כו':", "הא", "תנינא", "חדא", "זימנא", "ספק", "ר\"מ", "ורבי", "יהודה", "אומרים", "הרי", "זה", "חמר", "גמל"]
def paragraph4 : List String := ["אמר", "רב", "ששת", "לא", "תימא", "טעמא", "דר\"מ", "ספק", "עירב", "ספק", "לא", "עירב", "הוא", "דהוי", "חמר", "גמל", "אבל", "ודאי", "לא", "עירב", "לא", "הוי", "חמר", "גמל"]
def paragraph5 : List String := ["אלא", "אפילו", "ודאי", "לא", "עירב", "הוי", "חמר", "גמל", "דהא", "הכא", "ודאי", "לא", "עירב", "וקא", "הוי", "חמר", "גמל:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev narrow (certain : Bool) := !certain
abbrev camelDriver (certain : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 19).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["ורבי", "יהודה", "אומרים"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 3 = ["לא", "תימא", "טעמא"]) ∧
    (narrow c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 7 = ["אפילו", "ודאי", "לא", "עירב", "הוי", "חמר", "גמל"]) ∧
    (camelDriver c = true ∧ (camelDriver c = narrow c ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CertainlyNoEruv
