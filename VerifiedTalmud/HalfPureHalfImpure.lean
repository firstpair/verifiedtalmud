import VerifiedTalmud.Catalog
/-! 79b:5–7. The first flag marks that the impure are a minority. Rav Kahana is left unlinked among his namesakes. On this version the impure keep the second Pesach whether they are a minority or half. -/
namespace Talmud.HalfPureHalfImpure
open Catalog

def paragraph5 : List String := ["ואלא", "קשיא", "לרב", "כהנא", "אמר", "לך", "רב", "כהנא", "נטמאו", "מיעוט", "הקהל", "טהורין", "עושין", "את", "הראשון", "וטמאין", "עושין", "את", "השני", "הא", "פלגא", "ופלגא", "טהורין", "עושין", "את", "הראשון", "אבל", "טמאין", "אינן", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני"]
def paragraph6 : List String := ["התינח", "ללישנא", "בתרא", "דרב", "כהנא", "אלא", "להך", "לישנא", "דאמר", "רב", "כהנא", "טהורים", "עושין", "את", "הראשון", "וטמאין", "עושין", "את", "השני", "מאי", "איכא", "למימר"]
def paragraph7 : List String := ["אמר", "לך", "רב", "כהנא", "הוא", "הדין", "דאפילו", "פלגא", "ופלגא", "נמי", "טהורין", "עושין", "את", "הראשון", "וטמאין", "עושין", "את", "השני", "והאי", "דקתני", "מיעוט", "הקהל", "איידי", "דתנא", "רישא", "רובו", "תנא", "נמי", "סיפא", "מיעוטו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev impureObserveSecond (minorityImpure firstVersion : Bool) := minorityImpure || !firstVersion

theorem textualCase (v : Bool) :
    ((words.drop 19).take 17 = ["הא", "פלגא", "ופלגא", "טהורין", "עושין", "את", "הראשון", "אבל", "טמאין", "אינן", "עושין", "לא", "את", "הראשון", "ולא", "את", "השני"]) ∧
    (impureObserveSecond false true = false ∧ impureObserveSecond true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (m : Bool) :
    ((words.drop 62).take 6 = ["הוא", "הדין", "דאפילו", "פלגא", "ופלגא", "נמי"]) ∧
    (impureObserveSecond m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HalfPureHalfImpure
