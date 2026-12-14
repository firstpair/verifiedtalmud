import VerifiedTalmud.Catalog
/-! 88b:2–3. Rabbi Zeira takes four by four cubits as an area that absorbs the water; a smaller area does not. The definition measures the area in square cubits. Abaye: a long, narrow courtyard. Eight by two cubits has the area that absorbs the water, but it is no square of four cubits fit for sprinkling. -/
namespace Talmud.LongNarrowCourtyardAbsorbs
open Catalog

def paragraph2 : List String := ["ר'", "זירא", "אמר", "ד'", "אמות", "תיימי", "פחות", "מד'", "אמות", "לא", "תיימי"]
def paragraph3 : List String := ["מאי", "בינייהו", "אמר", "אביי", "אריך", "וקטין", "איכא", "בינייהו"]

def words : List String := paragraph2 ++ paragraph3
abbrev zeiraAbsorbs (length width : Nat) : Bool := length * width ≥ 16
abbrev squareOfFour (length width : Nat) : Bool := length ≥ 4 && width ≥ 4

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["זירא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 13).take 3 = ["אמר", "אביי", "אריך"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 3 = ["אמות", "תיימי", "פחות"]) ∧
    (zeiraAbsorbs 4 4 = true ∧ zeiraAbsorbs 3 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 4 = ["אריך", "וקטין", "איכא", "בינייהו"]) ∧
    (zeiraAbsorbs 8 2 = true ∧ squareOfFour 8 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LongNarrowCourtyardAbsorbs
