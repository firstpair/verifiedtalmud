import VerifiedTalmud.Catalog
/-! 6a:11–13. Replacement after loss, limited to the three formulas here. -/
namespace Talmud.ReplacementCondition
open Catalog

inductive Formula where | vow | gift | qualified deriving DecidableEq
def replaces (p : Person) (f : Formula) (loss : Bool) := p = «rava» && f == .vow && loss
theorem giftLike (lost : Bool) :
    replaces «rava» .qualified lost = replaces «rava» .gift lost := by cases lost <;> decide
theorem difference (lost : Bool) :
    replaces «rava» .qualified lost ≠ replaces «rava» .vow lost ↔ lost = true := by cases lost <;> decide

end Talmud.ReplacementCondition
