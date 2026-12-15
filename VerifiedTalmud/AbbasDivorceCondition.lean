import VerifiedTalmud.Catalog
/-! 82b:7. The model tests the route to full control in Abba’s case, with her entitlement limited to the marriage contract. The negative inference excludes that route without divorce even if the financial condition is posited. -/
namespace Talmud.AbbasDivorceCondition
open Catalog

def words : List String := ["גרשה", "אין", "לה", "אלא", "כתובתה:", "גרשה", "אין", "לא", "גרשה", "לא", "קא", "משמע", "לן", "כדרבי", "אבא:"]

abbrev fullControl (divorced paidOnlyContract : Bool) := divorced && paidOnlyContract

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 13).take 2 = ["כדרבי", "אבא:"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 5 = ["גרשה", "אין", "לה", "אלא", "כתובתה:"]) ∧
    (fullControl true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 5).take 5 = ["גרשה", "אין", "לא", "גרשה", "לא"] ∧
     (words.drop 13).take 2 = ["כדרבי", "אבא:"]) ∧
    (fullControl false c = false ∧ (fullControl true c = true → c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AbbasDivorceCondition
