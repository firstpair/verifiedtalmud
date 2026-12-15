import VerifiedTalmud.Catalog
/-! 42a:13. Treat a stated exemption as binding within the case to which it applies. Show that the absence of an express exemption allows both assignments in this model of the argument. -/
namespace Talmud.AshisLimitOnExtendingLeniency
open Catalog

def words : List String := ["ורב", "אשי", "אמר", "אטו", "כולהו", "חדא", "מחיתא", "מחיתינהו", "היכא", "דאיתמר", "איתמר", "והיכא", "דלא", "איתמר", "לא", "איתמר:"]

abbrev compatible (stated exempt : Bool) := !stated || exempt

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["ורב", "אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["ורב", "אשי", "אמר"] ∧
     (words.drop 8).take 3 = ["היכא", "דאיתמר", "איתמר"]) ∧
    (compatible true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 11).take 5 = ["והיכא", "דלא", "איתמר", "לא", "איתמר:"]) ∧
    ((compatible true true && compatible false false && compatible false true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshisLimitOnExtendingLeniency
