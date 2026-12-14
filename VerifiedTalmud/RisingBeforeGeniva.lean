import VerifiedTalmud.Catalog
/-! 31b:10. The flags record learning and contentiousness. The paragraph does not say which of Rav Huna and Rav Ḥisda made which remark. Treat the second remark as an objection that defeats the first. This is one reading of the exchange. -/
namespace Talmud.RisingBeforeGeniva
open Catalog

def words : List String := ["רב", "הונא", "ורב", "חסדא", "הוו", "יתבי", "חליף", "ואזיל", "גניבא", "עלייהו", "אמר", "חד", "לחבריה", "ניקום", "מקמיה", "דבר", "אוריין", "הוא", "א\"ל", "אידך", "מקמי", "פלגאה", "ניקום", "אדהכי", "אתא", "איהו", "לגבייהו", "אמר", "להו", "במאי", "עסקיתו", "אמרו", "ליה", "ברוחות"]

abbrev rise (scholar quarrelsome : Bool) := scholar && !quarrelsome

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  if p = «geniva» then decide ((words.drop 8).take 1 = ["גניבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «geniva» = true ∧
     (words.drop 13).take 5 = ["ניקום", "מקמיה", "דבר", "אוריין", "הוא"]) ∧
    (rise s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s q : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «geniva» = true ∧
     (words.drop 20).take 3 = ["מקמי", "פלגאה", "ניקום"]) ∧
    (rise s q = true ↔ s = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases q <;> decide

end Talmud.RisingBeforeGeniva
