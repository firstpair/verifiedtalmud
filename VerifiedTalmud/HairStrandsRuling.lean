import VerifiedTalmud.Catalog
/-! 57b:2–3. A true flag means that water passes through the strand. A true flag marks strands of hair and a false flag strands of wool. The ruling as reported covers hair only. -/
namespace Talmud.HairStrandsRuling
open Catalog

def paragraph2 : List String := ["ר'", "יהודה", "אומר", "של", "צמר", "ושל", "שער", "אין", "חוצצין", "מפני", "שהמים", "באין", "בהן:"]
def paragraph3 : List String := ["אמר", "רב", "יוסף", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יהודה", "בחוטי", "שער"]

def words : List String := paragraph2 ++ paragraph3
abbrev interposes (waterEnters : Bool) := !waterEnters
abbrev ruled (hair : Bool) := hair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["יהודה", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 1 = ["יוסף"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 1 = ["שמואל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 10 = ["של", "צמר", "ושל", "שער", "אין", "חוצצין", "מפני", "שהמים", "באין", "בהן:"]) ∧
    (interposes w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 5 = ["הלכה", "כרבי", "יהודה", "בחוטי", "שער"]) ∧
    (ruled h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HairStrandsRuling
