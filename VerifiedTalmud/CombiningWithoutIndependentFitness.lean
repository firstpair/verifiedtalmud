import VerifiedTalmud.Catalog
/-! 19a:16. Abstract the question to two properties of the same item. Provide a Boolean witness to compatibility. This fragment supplies the affirmative answer without a concrete example. -/
namespace Talmud.CombiningWithoutIndependentFitness
open Catalog

def words : List String := ["ומי", "איכא", "מידי", "דאצטרופי", "מצטרף", "והוא", "עצמו", "אינו", "כשר", "אמר", "רבי", "יצחק", "בן", "אלישב", "אין"]

abbrev exampleCase (combines alone : Bool) := combines = true ∧ alone = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elyashiv» then decide ((words.drop 10).take 4 = ["רבי", "יצחק", "בן", "אלישב"]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     (words.drop 3).take 6 = ["דאצטרופי", "מצטרף", "והוא", "עצמו", "אינו", "כשר"]) ∧
    (exampleCase c a ↔ ¬ (c = true → a = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak-b-elyashiv» = true ∧
     (words.drop 9).take 6 = ["אמר", "רבי", "יצחק", "בן", "אלישב", "אין"]) ∧
    (∃ c a : Bool, exampleCase c a) := by
  refine ⟨by decide, ?_⟩
  exact ⟨true, false, rfl, rfl⟩

end Talmud.CombiningWithoutIndependentFitness
