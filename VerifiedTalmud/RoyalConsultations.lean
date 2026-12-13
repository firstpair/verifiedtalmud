import VerifiedTalmud.Catalog
/-! Sanhedrin 16b:1. Index the four roles in the exposition of the verse. -/
namespace Talmud.RoyalConsultations
open Catalog

def citation : List String := ["אחיתופל", "בניהו", "בן", "יהוידע", "ואביתר", "ושר", "צבא", "למלך", "יואב"]
def court : List String := ["ובניהו", "בן", "יהוידע", "זו", "סנהדרין"]
def oracle : List String := ["אביתר", "אלו", "אורים", "ותומים"]

def order := [«achitofel»,«beniyahu»,«abiathar»,«yoav»]
theorem between (p : Person) :
    p ∈ order ∧ p ≠ «achitofel» ∧ p ≠ «yoav» ↔ p = «beniyahu» ∨ p = «abiathar» := by
  have : «beniyahu» ≠ «achitofel» ∧ «beniyahu» ≠ «yoav» ∧ «abiathar» ≠ «achitofel» ∧ «abiathar» ≠ «yoav» := by decide
  simp only [order,List.mem_cons,List.not_mem_nil]
  grind
theorem patronymic : (citation.drop 1).take 3 = ["בניהו","בן","יהוידע"] ∧
    order[1]? = some «beniyahu» ∧ order[2]? = some «abiathar» := by decide
def gloss (p : Person) (words : List String) :=
  p = «beniyahu» ∧ words = court ∨ p = «abiathar» ∧ words = oracle
theorem distinguish (p : Person) (w : List String) (h : gloss p w) :
    (w.getLast? = some "סנהדרין" ↔ p = «beniyahu») ∧ (w.getLast? = some "ותומים" ↔ p = «abiathar») := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Talmud.RoyalConsultations
