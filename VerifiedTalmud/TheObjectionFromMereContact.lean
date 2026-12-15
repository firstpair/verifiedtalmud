import VerifiedTalmud.Catalog
/-! 16b:17. Take the instruction as withholding full pressure. Only the proposed force condition is modeled. If force is required and absent, adding any further eligibility condition cannot change the negative result. -/
namespace Talmud.TheObjectionFromMereContact
open Catalog

def words : List String := ["לעולם", "אימא", "לך", "בעינן", "בכל", "כחו", "דאמר", "להו", "אקפו", "ידייכו", "אי", "הכי", "לא", "מפני", "שסמיכה", "בנשים", "תיפוק", "ליה", "דאינה", "לסמיכה", "כלל"]

abbrev qualifies79 (requiresForce appliesForce : Bool) := !requiresForce || appliesForce

theorem textualCase (r : Bool) :
    ((words.drop 3).take 3 = ["בעינן", "בכל", "כחו"] ∧
     (words.drop 8).take 2 = ["אקפו", "ידייכו"]) ∧
    (qualifies79 r false = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (eligible : Bool) :
    ((words.drop 12).take 9 = ["לא", "מפני", "שסמיכה", "בנשים", "תיפוק", "ליה", "דאינה", "לסמיכה", "כלל"]) ∧
    ((qualifies79 true false && eligible) = qualifies79 true false) := by
  refine ⟨by decide, ?_⟩
  cases eligible <;> decide

end Talmud.TheObjectionFromMereContact
