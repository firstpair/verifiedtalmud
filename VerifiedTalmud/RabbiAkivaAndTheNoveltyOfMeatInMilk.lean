import VerifiedTalmud.Catalog
/-! 37a:16. A novelty cannot serve as a source for a general principle; the flags mark the novelty and the rule stated for that case. The Gemara says Rabbi Akiva too agrees; anyone the model marks as agreeing is he. -/
namespace Talmud.RabbiAkivaAndTheNoveltyOfMeatInMilk
open Catalog

def words : List String := ["ורבי", "עקיבא", "נמי", "בשר", "בחלב", "חידוש", "הוא", "אלא"]

abbrev generalizes (novelty explicitRule : Bool) : Bool := explicitRule && !novelty
abbrev agrees (p : Person) : Bool := decide (p = «rabbi-akiva»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["בשר", "בחלב", "חידוש", "הוא"]) ∧
    (generalizes true g = false ∧ generalizes false true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["ורבי", "עקיבא", "נמי"]) ∧
    (∀ p : Person, agrees p = true → p = «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiAkivaAndTheNoveltyOfMeatInMilk
