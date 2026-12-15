import VerifiedTalmud.Catalog
/-! 56b:3. Abaye reminds Rav Yosef that he explained Rav Mattana’s ruling as a case where the man struck the animal with a stick; so too the mishna may speak of bandits who struck it, even without leading it. The flags mark striking and leading. Abaye says it to Rav Yosef; anyone the model marks as raising the point is Abaye. -/
namespace Talmud.BanditsWhoStruckTheAnimal
open Catalog

def words : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "הכישה", "אמרת", "לן", "ולסטים", "נמי", "דהכישוה:"]

abbrev inTheirCustody (struck led : Bool) : Bool := struck || led
abbrev objects (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 2 = ["לרב", "יוסף"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 3 = ["הכישה", "אמרת", "לן"]) ∧
    (inTheirCustody true false = true ∧ inTheirCustody false false = false ∧ inTheirCustody s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "אביי", "לרב", "יוסף"]) ∧
    (∀ p : Person, objects p = true → p = «abaye») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.BanditsWhoStruckTheAnimal
