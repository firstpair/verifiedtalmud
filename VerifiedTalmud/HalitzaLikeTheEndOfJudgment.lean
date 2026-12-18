import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 104a:4–6. The flag marks the view of Rabbi Elazar. The first tanna validates ḥalitza at night; Rabbi Elazar invalidates it. The flag marks the view of Rabbi Elazar, who likens ḥalitza to the conclusion of judgment, which may not take place at night; the first tanna likens it to the opening of judgment, which may. -/
namespace Talmud.HalitzaLikeTheEndOfJudgment
open Catalog

def paragraph4 : List String := ["מתני׳", "חלצה", "בלילה", "חליצתה", "כשרה", "ורבי", "אלעזר", "פוסל", "בשמאל", "חליצתה", "פסולה", "ור'", "אלעזר", "מכשיר:"]
def paragraph5 : List String := ["גמ׳", "לימא", "בהא", "קמיפלגי", "דמר", "סבר", "מקשינן", "ריבים", "לנגעים", "ומר", "סבר", "לא", "מקשינן", "ריבים", "לנגעים"]
def paragraph6 : List String := ["לא", "דכ\"ע", "לא", "מקשינן", "ריבים", "לנגעים", "דאי", "מקשינן", "אפילו", "גמר", "דין", "בלילה", "נמי", "לא", "והכא", "בהא", "קמיפלגי", "מר", "סבר", "חליצה", "כתחלת", "דין", "דמיא", "ומר", "סבר", "חליצה", "כגמר", "דין", "דמיא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev validAtNight (elazar : Bool) : Bool := !elazar
abbrev nightAllowed (likeEndOfJudgment : Bool) : Bool := !likeEndOfJudgment


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((paragraph4.drop 5).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase  :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (((words.drop 1).take 7 = ["חלצה", "בלילה", "חליצתה", "כשרה", "ורבי", "אלעזר", "פוסל"]) ∧
    (validAtNight false = true ∧ validAtNight true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (((words.drop 46).take 12 = ["מר", "סבר", "חליצה", "כתחלת", "דין", "דמיא", "ומר", "סבר", "חליצה", "כגמר", "דין", "דמיא"]) ∧
    (validAtNight e = nightAllowed e)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HalitzaLikeTheEndOfJudgment
