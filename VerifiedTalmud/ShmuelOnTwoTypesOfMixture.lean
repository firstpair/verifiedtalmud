import VerifiedTalmud.Catalog
/-! 29b:12. The preceding clause identifies Shmuel. For a positive admixture he does not extend the rule for the same kind to unlike kinds below the flavor threshold. The report follows Rabbi Shimon after Passover. Within this comparison neither kind of mixture is prohibited then. -/
namespace Talmud.ShmuelOnTwoTypesOfMixture
open Catalog

def words : List String := ["שלא", "במינן", "אטו", "מינן", "לא", "גזר", "שלא", "בזמנו", "בין", "במינן", "בין", "שלא", "במינן", "מותרין", "כר'", "שמעון"]

abbrev barred773 (during same flavor : Bool) := during && (same || flavor)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 6 = ["שלא", "במינן", "אטו", "מינן", "לא", "גזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 15).take 1 = ["שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["שלא", "במינן", "אטו", "מינן", "לא", "גזר"]) ∧
    (barred773 true true f ≠ barred773 true false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 10 = ["שלא", "בזמנו", "בין", "במינן", "בין", "שלא", "במינן", "מותרין", "כר'", "שמעון"]) ∧
    (barred773 false k f = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases f <;> decide

end Talmud.ShmuelOnTwoTypesOfMixture
