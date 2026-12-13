import VerifiedTalmud.Catalog
/-! 129b:4. Model Ashi’s two branches for distinct death dates. Ties are deliberately unresolved. -/
namespace Talmud.SuccessorOrder
open Catalog

def orderText : List String := ["מת", "ראשון", "קנה", "שני", "מת", "שני", "קנה", "שלישי", "ואם", "מת", "שני", "בחיי", "ראשון", "יחזרו", "נכסים", "ליורשי", "ראשון"]

inductive Destination where | third | firstHeirs deriving DecidableEq
def result (a b : Nat) : Option Destination :=
  if a < b then some .third else if b < a then some .firstHeirs else none
def answer (p : Person) (a b : Nat) := if p = «rav-ashi» then result a b else none
theorem branches (a b : Nat) :
    (answer «rav-ashi» a b = some .third ↔ a < b) ∧
    (answer «rav-ashi» a b = some .firstHeirs ↔ b < a) := by
  simp [answer,result]; grind
theorem determined (a b : Nat) : answer «rav-ashi» a b = none ↔ a = b := by
  simp [answer,result]; grind
theorem shifted (a b n : Nat) : answer «rav-ashi» (a+n) (b+n) = answer «rav-ashi» a b := by simp [answer,result]

end Talmud.SuccessorOrder
