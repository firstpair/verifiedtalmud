import VerifiedTalmud.Catalog
/-! 59b:15. The derivation turns on whether the blood has separate legal status from the flesh. Their blood is classed with their flesh. Only the scope of this particular prohibition is at issue. -/
namespace Talmud.BloodDistinctFromFlesh
open Catalog

def words : List String := ["ומאי", "תלמודא", "א\"ר", "הונא", "דמו", "מי", "שדמו", "חלוק", "מבשרו", "יצאו", "שרצים", "שאין", "דמם", "חלוק", "מבשרם"]

inductive BloodStatus where
  | distinct
  | partOfFlesh
def withinBloodRule : BloodStatus → Bool
  | .distinct => true
  | .partOfFlesh => false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["הונא", "דמו"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 4 = ["מי", "שדמו", "חלוק", "מבשרו"]) ∧
    (withinBloodRule .distinct = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : BloodStatus) :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 6 = ["יצאו", "שרצים", "שאין", "דמם", "חלוק", "מבשרם"]) ∧
    (withinBloodRule x = false ↔ x = .partOfFlesh) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [withinBloodRule]

end Talmud.BloodDistinctFromFlesh
