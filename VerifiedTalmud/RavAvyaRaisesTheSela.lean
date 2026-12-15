import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22a:8. The objection is Rav Avya’s; anyone the model marks as raising it is Rav Avya. The cited words open Rav Avya’s objection from a teaching about a sela; the model marks him as the objector. -/
namespace Talmud.RavAvyaRaisesTheSela
open Catalog

def words : List String := ["מתיב", "רב", "אויא", "סלע", "של"]

abbrev objector (p : Person) : Bool := decide (p = «rav-avya»)

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 2).take 1 = ["אויא"]) else
  false

theorem textualCase  :
    (inPassage «rav-avya» = true ∧
     (words.drop 0).take 3 = ["מתיב", "רב", "אויא"]) ∧
    (∀ p : Person, objector p = true → p = «rav-avya») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence  :
    (inPassage «rav-avya» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רב", "אויא", "סלע", "של"]) ∧
    (objector «rav-avya» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAvyaRaisesTheSela
