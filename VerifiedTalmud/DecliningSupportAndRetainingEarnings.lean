import VerifiedTalmud.Catalog
/-! 8b:7. Under Rav Huna’s option the first coordinate counts support received under this arrangement. The second coordinate counts earnings she retains under the exchange. Work itself may still produce income. -/
namespace Talmud.DecliningSupportAndRetainingEarnings
open Catalog

def words : List String := ["כדרב", "הונא", "דאמר", "רב", "הונא", "יכולה", "אשה", "שתאמר", "לבעלה", "איני", "ניזונית", "ואיני", "עושה:"]

abbrev exchange (declines : Bool) (support earnings : Nat) := if declines then (0, earnings) else (support, 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (s e : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 6 = ["יכולה", "אשה", "שתאמר", "לבעלה", "איני", "ניזונית"]) ∧
    ((exchange true s e).1 = 0) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (s e : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 11).take 2 = ["ואיני", "עושה:"]) ∧
    ((exchange true s e).2 = e ∧ (exchange false s e).2 = 0) := by
  refine ⟨by decide, ?_⟩
  constructor <;> rfl

end Talmud.DecliningSupportAndRetainingEarnings
