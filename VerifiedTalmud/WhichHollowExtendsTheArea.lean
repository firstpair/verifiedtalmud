import VerifiedTalmud.Catalog
/-! 54a:3. Measure the prior area in units and the further reach toward the skull in additional units. The shoulder reading repeats the original area. The thigh remains the endpoint. A positive additional stretch makes the new reading strictly broader. -/
namespace Talmud.WhichHollowExtendsTheArea
open Catalog

def words : List String := ["מאי", "כפא", "אילימא", "כפא", "דידא", "היינו", "כנגד", "בני", "מעיים", "אלא", "מכפא", "דמוחא", "עד", "אטמא"]

abbrev extent401 (skull : Bool) (prior extra : Nat) := if skull then prior + extra else prior

theorem textualCase (n d : Nat) :
    ((words.drop 2).take 7 = ["אילימא", "כפא", "דידא", "היינו", "כנגד", "בני", "מעיים"]) ∧
    (extent401 false n d = n) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (n d : Nat) :
    ((words.drop 9).take 5 = ["אלא", "מכפא", "דמוחא", "עד", "אטמא"]) ∧
    (n < extent401 true n d ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  simp [extent401]

end Talmud.WhichHollowExtendsTheArea
