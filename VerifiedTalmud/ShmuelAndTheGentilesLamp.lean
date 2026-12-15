import VerifiedTalmud.Catalog
/-! 122b:2. Shmuel turned away while he assumed the lamp was lit for him, and turned back once he saw the gentile reading a document by it, lit for himself. The flags mark lighting for the Jew and for the gentile’s own use. Avin Toran, the host, has no catalog entry. Shmuel, the Amora; anyone the model marks as turning away is he. -/
namespace Talmud.ShmuelAndTheGentilesLamp
open Catalog

def words : List String := ["שמואל", "איקלע", "לבי", "אבין", "תורן", "אתא", "ההוא", "נכרי", "אדליק", "שרגא", "אהדרינהו", "שמואל", "לאפיה", "כיון", "דחזא", "דאייתי", "שטר", "וקא", "קרי", "אמר", "אדעתא", "דנפשיה", "הוא", "דאדליק", "אהדרינהו", "איהו", "לאפיה", "גבי", "שרגא:"]

abbrev mayBenefit (forJew forHimself : Bool) : Bool := forHimself || !forJew
abbrev turned (p : Person) : Bool := decide (p = «shmuel-(amora)»)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שמואל"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 4 = ["אדעתא", "דנפשיה", "הוא", "דאדליק"]) ∧
    (mayBenefit true false = false ∧ mayBenefit j true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 3 = ["אהדרינהו", "שמואל", "לאפיה"]) ∧
    (∀ p : Person, turned p = true → p = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ShmuelAndTheGentilesLamp
