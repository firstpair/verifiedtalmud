import VerifiedTalmud.Catalog
/-! 69a:12–13. The first flag selects Rava’s reading; the second says the infant is healthy. Rabba allows it for a healthy infant, who is already fit, but not for a sick one. Rava says all infants count as sick with respect to circumcision, so on his reading one may heat water for neither. -/
namespace Talmud.HeatingWaterForTheInfantOnShabbat
open Catalog

def paragraph12 : List String := ["אמר", "רבה", "לדברי", "ר'", "אליעזר", "קטן", "בריא", "מחמין", "לו", "חמין", "להברותו", "ולמולו", "בשבת", "דהא", "חזי", "ליה", "קטן", "חולה", "אין", "מחמין", "לו", "חמין", "להברותו", "ולמולו", "דהא", "לא", "חזי", "ליה"]
def paragraph13 : List String := ["אמר", "רבא", "ואי", "בריא", "הוא", "למה", "ליה", "חמין", "להברותו", "אלא", "אמר", "רבא", "הכל", "חולין", "הן", "אצל", "מילה", "אחד", "קטן", "בריא", "ואחד", "קטן", "חולה", "אין", "מחמין", "לו", "חמין", "להברותו", "ולמולו", "בשבת", "דהא", "לא", "חזי"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayHeatWater (ravaView healthyInfant : Bool) : Bool := !ravaView && healthyInfant

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "לדברי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 3 = ["לדברי", "ר'", "אליעזר"]) else
  if p = «rava» then decide ((words.drop 37).take 4 = ["אלא", "אמר", "רבא", "הכל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 8 = ["קטן", "בריא", "מחמין", "לו", "חמין", "להברותו", "ולמולו", "בשבת"]) ∧
    (mayHeatWater false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["הכל", "חולין", "הן", "אצל", "מילה"]) ∧
    (mayHeatWater true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HeatingWaterForTheInfantOnShabbat
