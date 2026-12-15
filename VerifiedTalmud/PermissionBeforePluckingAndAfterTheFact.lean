import VerifiedTalmud.Catalog
/-! 25a:16. Use the suggested comparison between plucking for slaughter and plucking for inspection. The source permission and the transfer are explicit premises of the model. Holding the aftermath fixed as permitted, either value of the prior permission flag is consistent with transfer of that aftermath alone. The text draws the stronger conclusion. -/
namespace Talmud.PermissionBeforePluckingAndAfterTheFact
open Catalog

def words : List String := ["אלא", "לאו", "אתולש", "שמע", "מינה", "לכתחלה", "ש\"מ:"]

abbrev transfer77 (source target : Bool) := source = true → target = true

theorem textualCase (t : Bool) :
    ((words.drop 0).take 7 = ["אלא", "לאו", "אתולש", "שמע", "מינה", "לכתחלה", "ש\"מ:"]) ∧
    (transfer77 true t → t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    ((words.drop 2).take 5 = ["אתולש", "שמע", "מינה", "לכתחלה", "ש\"מ:"]) ∧
    ((transfer77 true true ∧ transfer77 a true) ∧ (transfer77 true a ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PermissionBeforePluckingAndAfterTheFact
