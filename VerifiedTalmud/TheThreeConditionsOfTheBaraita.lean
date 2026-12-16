import VerifiedTalmud.Catalog
/-! 5b:1. The baraita before Rabbi Yohanan joins Torah study and charity to bereavement. The test tracks the full stated premise. The conjunction cannot be reduced to the final clause. No converse about forgiveness in other circumstances is asserted. -/
namespace Talmud.TheThreeConditionsOfTheBaraita
open Catalog

def words : List String := ["וקובר", "את", "בניו", "מוחלין", "לו", "על", "כל", "עונותיו"]

abbrev antecedent557 (study charity loss : Bool) := study && charity && loss

theorem textualCase (s c : Bool) :
    ((words.drop 0).take 8 = ["וקובר", "את", "בניו", "מוחלין", "לו", "על", "כל", "עונותיו"]) ∧
    (antecedent557 s c true = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence  :
    ((words.drop 0).take 8 = ["וקובר", "את", "בניו", "מוחלין", "לו", "על", "כל", "עונותיו"]) ∧
    (antecedent557 false false true = false ∧ antecedent557 true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeConditionsOfTheBaraita
