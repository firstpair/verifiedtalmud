import VerifiedTalmud.Catalog
/-! 70a:4. No authorization is written to collect movables that the holder denies having. The first flag is that the claim is for movables; the second that the holder denied them. Writing it after a denial looks like a lie; if he did not deny, it is written. The first flag is that the claim is for movables; the second that the holder denied them. -/
namespace Talmud.NehardeaAuthorizationForMovables
open Catalog

def words : List String := ["איכא", "דאמרי", "אמרי", "נהרדעי", "לא", "כתבינן", "אורכתא", "אמטלטלי", "דכפריה", "טעמא", "דכפריה", "דמיחזי", "כשיקרא", "אבל", "לא", "כפריה", "כתבינן"]

abbrev writeAuthorization (movables denied : Bool) : Bool := !movables || !denied

theorem textualCase (d : Bool) :
    ((words.drop 4).take 5 = ["לא", "כתבינן", "אורכתא", "אמטלטלי", "דכפריה"]) ∧
    (writeAuthorization true true = false ∧ writeAuthorization false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    ((words.drop 9).take 8 = ["טעמא", "דכפריה", "דמיחזי", "כשיקרא", "אבל", "לא", "כפריה", "כתבינן"]) ∧
    (writeAuthorization true false = true ∧ writeAuthorization m true = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NehardeaAuthorizationForMovables
