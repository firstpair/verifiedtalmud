import VerifiedTalmud.Catalog
/-! 154a:1–3. Rav Ḥisda and Rabba bar Rav Huna hold that it is by certifying the deed. The Rabbis are aligned with Rabbi Yaakov, who is not named here because several bear the name. -/
namespace Talmud.ProofByWitnessesOrCertification
open Catalog

def paragraph1 : List String := ["ראיה", "במאי", "רב", "הונא", "אמר", "ראיה", "בעדים", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "אמרי", "ראיה", "בקיום", "השטר"]
def paragraph2 : List String := ["רב", "הונא", "אמר", "ראיה", "בעדים", "קא", "מיפלגי", "בפלוגתא", "דר'", "יעקב", "ורבי", "נתן"]
def paragraph3 : List String := ["(סימן", "מניח)", "רבי", "מאיר", "כרבי", "נתן", "ורבנן", "כרבי", "יעקב"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev byWitnesses (p : Person) : Bool := decide (p = «rav-huna»)
abbrev sidesWith (p : Person) : Option Person := if p = «rabbi-meir» then some «rabbi-natan-habavli» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 9).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 27).take 2 = ["ורבי", "נתן"]) else
  if p = «rabbi-meir» then decide ((words.drop 32).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 15 = ["רב", "הונא", "אמר", "ראיה", "בעדים", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "אמרי", "ראיה", "בקיום", "השטר"]) ∧
    (byWitnesses «rav-huna» = true ∧ byWitnesses «rav-chisda» = false ∧ byWitnesses «rabbah-b-rav-huna» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 4 = ["רבי", "מאיר", "כרבי", "נתן"]) ∧
    (sidesWith «rabbi-meir» = some «rabbi-natan-habavli») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProofByWitnessesOrCertification
