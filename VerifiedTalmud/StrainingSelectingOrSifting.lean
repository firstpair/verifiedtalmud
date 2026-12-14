import VerifiedTalmud.Catalog
/-! 138a:8–9. Labor 1 is selecting, Rabba’s answer; labor 2 is sifting, Rabbi Zeira’s. Plain Rabba is taken as Rabba bar Naḥmani. One who selects takes the food and leaves the refuse, and so does one who strains. -/
namespace Talmud.StrainingSelectingOrSifting
open Catalog

def paragraph8 : List String := ["משום", "מאי", "מתרינן", "ביה", "רבה", "אמר", "משום", "בורר", "רבי", "זירא", "אמר", "משום", "מרקד"]
def paragraph9 : List String := ["אמר", "רבה", "כוותי", "דידי", "מסתברא", "מה", "דרכו", "של", "בורר", "נוטל", "אוכל", "ומניח", "הפסולת", "אף", "הכא", "נמי", "נוטל", "את", "האוכל", "ומניח", "את", "הפסולת"]

def words : List String := paragraph8 ++ paragraph9
abbrev labor (p : Person) : Nat := if p = «rabbah-b-nachmani» then 1 else if p = «rav-zera» then 2 else 0
abbrev selecting (takesFood leavesRefuse : Bool) := takesFood && leavesRefuse

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 4).take 4 = ["רבה", "אמר", "משום", "בורר"]) else
  if p = «rav-zera» then decide ((words.drop 8).take 3 = ["רבי", "זירא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 9 = ["רבה", "אמר", "משום", "בורר", "רבי", "זירא", "אמר", "משום", "מרקד"]) ∧
    (labor «rabbah-b-nachmani» = 1 ∧ labor «rav-zera» = 2 ∧ labor «rabbah-b-nachmani» ≠ labor «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 8 = ["מה", "דרכו", "של", "בורר", "נוטל", "אוכל", "ומניח", "הפסולת"]) ∧
    (selecting f r = true ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.StrainingSelectingOrSifting
