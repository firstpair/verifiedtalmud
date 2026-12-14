import VerifiedTalmud.Catalog
/-! 67a:1. The first flag marks the inner courtyard, the second that a resident of the outer courtyard forgot to join. The inner residents can close the door and use their own courtyard, so the inner courtyard stays permitted; only the outer one is affected. Inner courtyard (true) and outer courtyard (false) when the outer resident forgot: the inner is permitted and the outer prohibited. The paragraph names no one. -/
namespace Talmud.OuterResidentForgotTheEiruv
open Catalog

def words : List String := ["שכח", "אחד", "מן", "החיצונה", "ולא", "עירב", "ודאי", "פנימית", "מותרת", "דאחדא", "דשא", "ומשתמשא", "וחיצונה", "אסורה"]

abbrev mayCarry (innerCourtyard outerForgot : Bool) : Bool := innerCourtyard || !outerForgot

theorem textualCase (i f : Bool) :
    ((words.drop 6).take 6 = ["ודאי", "פנימית", "מותרת", "דאחדא", "דשא", "ומשתמשא"]) ∧
    (mayCarry i f = true ↔ (i = true ∨ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem consequence  :
    ((words.drop 12).take 2 = ["וחיצונה", "אסורה"]) ∧
    (mayCarry true true = true ∧ mayCarry false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterResidentForgotTheEiruv
