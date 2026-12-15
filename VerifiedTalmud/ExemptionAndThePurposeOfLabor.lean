import VerifiedTalmud.Catalog
/-! 85a:1. Assume the particular work was unnecessary for its own sake as in the aligned explanation. The conclusion concerns exemption only. Test the converse logically by allowing an independent exemption. No converse is asserted by Rabbi Shimon. -/
namespace Talmud.ExemptionAndThePurposeOfLabor
open Catalog

def words : List String := ["ורבי", "שמעון", "האמר", "כל", "מלאכה", "שאינה", "צריכה", "לגופה", "פטור", "עליה"]

abbrev principle (needed exempt : Nat → Prop) := ∀ work, ¬ needed work → exempt work

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (needed exempt : Nat → Prop) (w : Nat) (rule : principle needed exempt) (h : ¬ needed w) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 5 = ["כל", "מלאכה", "שאינה", "צריכה", "לגופה"]) ∧
    (exempt w) := by
  refine ⟨by decide, ?_⟩
  exact rule w h

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 2 = ["פטור", "עליה"]) ∧
    (∃ n e : Nat → Prop, principle n e ∧ n 0 ∧ e 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => True, fun _ => True, fun _ _ => trivial, trivial, trivial⟩

end Talmud.ExemptionAndThePurposeOfLabor
