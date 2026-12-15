import VerifiedTalmud.Catalog
/-! 23a:15. The objection turns on a guarantor for a marriage contract. The first flag marks a guarantor, the second that the debt is a ketubba. A guarantor of a ketubba is not bound to pay it, since he did no more than a favor; an ordinary guarantor is bound. -/
namespace Talmud.GuarantorOfAKetubba
open Catalog

def words : List String := ["ותיפוק", "ליה", "דערב", "דכתובה", "לא", "משתעבד"]

abbrev guarantorBound (guarantor forKetubba : Bool) : Bool := guarantor && !forKetubba

theorem textualCase (g : Bool) :
    ((words.drop 2).take 2 = ["דערב", "דכתובה"]) ∧
    (guarantorBound true true = false ∧ guarantorBound g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (k : Bool) :
    ((words.drop 4).take 2 = ["לא", "משתעבד"]) ∧
    (guarantorBound true false = true ∧ guarantorBound false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GuarantorOfAKetubba
