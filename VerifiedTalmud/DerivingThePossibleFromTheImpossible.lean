import VerifiedTalmud.Catalog
/-! 37b:8–9. The first flag marks Rabbi Eliezer’s rule that one derives the possible from the impossible. The second marks a juxtaposition that the verse imposes. Either suffices for the baraita. Both versions give the Rabbi Eliezer answer to Rav Aḥadevoi bar Ami; in the second he cites Rav Sheshet. The juxtaposition answer goes to Rav Sheshet in the first version and to Rav Pappa in the second. The catalog also lists this Rav Aḥadevoi as rav-achadvoi-b-ami. -/
namespace Talmud.DerivingThePossibleFromTheImpossible
open Catalog

def paragraph8 : List String := ["וכי", "דנין", "אפשר", "משאי", "אפשר"]
def paragraph9 : List String := ["אמר", "רב", "אחדבוי", "בר", "אמי", "ר'", "אליעזר", "היא", "דאמר", "דנין", "אפשר", "משאי", "אפשר", "ורב", "ששת", "אמר", "על", "כרחך", "הקישן", "הכתוב", "איכא", "דאמרי", "אמר", "רב", "אחדבוי", "בר", "אמי", "אמר", "רב", "ששת", "רבי", "אליעזר", "היא", "דאמר", "דנין", "אפשר", "משאי", "אפשר", "ורב", "פפא", "אמר", "על", "כרחך", "הקישן", "הכתוב"]

def words : List String := paragraph8 ++ paragraph9
abbrev derives (possibleFromImpossible juxtaposed : Bool) := possibleFromImpossible || juxtaposed
def juxtapositionAuthor (secondVersion : Bool) : Person := if secondVersion then «rav-pappa» else «rav-sheshet»

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 5).take 6 = ["אמר", "רב", "אחדבוי", "בר", "אמי", "ר'"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 35).take 3 = ["רבי", "אליעזר", "היא"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 3 = ["ורב", "ששת", "אמר"]) else
  if p = «rav-pappa» then decide ((words.drop 43).take 3 = ["ורב", "פפא", "אמר"]) else
  false

theorem textualCase (e j : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["וכי", "דנין", "אפשר", "משאי", "אפשר"]) ∧
    (derives false false = false ∧ (derives e j = true ↔ (e = true ∨ j = true))) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases j <;> decide

theorem consequence  :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 43).take 7 = ["ורב", "פפא", "אמר", "על", "כרחך", "הקישן", "הכתוב"]) ∧
    (juxtapositionAuthor false = «rav-sheshet» ∧ juxtapositionAuthor true = «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DerivingThePossibleFromTheImpossible
