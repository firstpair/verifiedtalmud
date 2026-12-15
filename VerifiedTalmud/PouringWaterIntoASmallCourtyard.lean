import VerifiedTalmud.Catalog
/-! 88b:6–7. The number is the side of the courtyard in cubits; one smaller than four by four may not receive water. The flag says the courtyard is under four cubits; the baraita fits Rabba and is difficult for Rabbi Zeira, who answers that it follows the Rabbis while the mishna follows ר"א בן יעקב, left unnamed. -/
namespace Talmud.PouringWaterIntoASmallCourtyard
open Catalog

def paragraph6 : List String := ["ת\"ש", "חצר", "שאין", "בה", "ד'", "אמות", "על", "ד'", "אמות", "אין", "שופכין", "לתוכה", "מים", "בשבת", "בשלמא", "לרבה", "ניחא", "אלא", "לר'", "זירא", "קשיא"]
def paragraph7 : List String := ["אמר", "לך", "ר'", "זירא", "הא", "מני", "רבנן", "היא", "ומתני'", "ר\"א", "בן", "יעקב", "היא"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayPour (side : Nat) : Bool := decide (4 ≤ side)
abbrev difficultFor (p : Person) (smallCourtyard : Bool) : Bool := decide (p = «rav-zera») && smallCourtyard

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 15).take 1 = ["לרבה"]) else
  if p = «rav-zera» then decide ((words.drop 19).take 1 = ["זירא"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 5 = ["אין", "שופכין", "לתוכה", "מים", "בשבת"]) ∧
    (mayPour s = true ↔ 4 ≤ s) := by
  refine ⟨by decide, ?_⟩
  simp [mayPour]

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 4 = ["הא", "מני", "רבנן", "היא"]) ∧
    (difficultFor «rav-zera» b = b ∧ difficultFor «rabbah-b-nachmani» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PouringWaterIntoASmallCourtyard
