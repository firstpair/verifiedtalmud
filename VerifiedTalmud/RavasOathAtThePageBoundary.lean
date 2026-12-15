import VerifiedTalmud.Catalog
import VerifiedTalmud.OathRemainder
/-! 97b:8. Import Rava’s hundred-dinar case at 98a. The model treats the admitted fifty as paid and the other fifty as due when the oath cannot be taken. Use the imported positive-multiple model. The balance is uniquely determined once the admitted amount and scale are fixed. -/
namespace Talmud.RavasOathAtThePageBoundary
open Catalog

def words : List String := ["ה\"ד", "עסק", "שבועה", "כדרבא"]

abbrev balanceDue := Talmud.OathRemainder.due «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["כדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["ה\"ד", "עסק", "שבועה", "כדרבא"]) ∧
    (balanceDue 1 50 50) := by
  refine ⟨by decide, ?_⟩
  unfold balanceDue Talmud.OathRemainder.due
  decide

theorem consequence (n a b c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 3 = ["עסק", "שבועה", "כדרבא"]) ∧
    (balanceDue n a b → balanceDue n a c → b = c) := by
  refine ⟨by decide, ?_⟩
  intro h k
  exact (Talmud.OathRemainder.secondHalf n a b h).1.symm.trans (Talmud.OathRemainder.secondHalf n a c k).1

end Talmud.RavasOathAtThePageBoundary
