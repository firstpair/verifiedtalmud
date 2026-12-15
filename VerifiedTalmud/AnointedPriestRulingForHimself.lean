import VerifiedTalmud.Catalog
/-! 6b:11. The first flag says his ruling was unwitting, the second that his act was unwitting. Both unwitting: he brings a bull. If either the ruling or the act was intentional he is exempt, for his ruling for himself is like a court’s ruling for the public. -/
namespace Talmud.AnointedPriestRulingForHimself
open Catalog

def words : List String := ["מתני׳", "הורה", "כהן", "משיח", "לעצמו", "שוגג", "ועשה", "שוגג", "מביא", "פר", "שוגג", "ועשה", "מזיד", "מזיד", "ועשה", "שוגג", "פטור", "שהוראת", "כהן", "משיח", "לעצמו", "כהוראת", "ב\"ד", "לצבור:"]

abbrev bringsBull (rulingUnwitting actUnwitting : Bool) : Bool := rulingUnwitting && actUnwitting

theorem textualCase (a : Bool) :
    ((words.drop 1).take 9 = ["הורה", "כהן", "משיח", "לעצמו", "שוגג", "ועשה", "שוגג", "מביא", "פר"]) ∧
    (bringsBull true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a r : Bool) :
    ((words.drop 10).take 7 = ["שוגג", "ועשה", "מזיד", "מזיד", "ועשה", "שוגג", "פטור"]) ∧
    (bringsBull false a = false ∧ bringsBull r false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.AnointedPriestRulingForHimself
