import VerifiedTalmud.Catalog
/-! 86b:1–2. Pulling acquires what is not normally lifted; the Gemara sets the mishna in large bundles, which are pulled. The first flag marks pulling, the second goods usually lifted. The first flag marks flax; the second marks that it slips away when pulled, so pulling does not secure it. -/
namespace Talmud.PulledProduceAndLargeBundles
open Catalog

def paragraph1 : List String := ["תא", "שמע", "המוכר", "פירות", "לחבירו", "משך", "ולא", "מדד", "קני", "והא", "פירות", "דבני", "הגבהה", "נינהו", "וקתני", "דקני", "במשיכה"]
def paragraph2 : List String := ["הכא", "במאי", "עסקינן", "בשליפי", "רברבי", "אי", "הכי", "אימא", "סיפא", "הלוקח", "פשתן", "מחבירו", "לא", "קנה", "עד", "שיטלטלנו", "ממקום", "זה", "למקום", "אחר", "אטו", "פשתן", "בשליפי", "רברבי", "מי", "לא", "עבדי", "שאני", "פשתן", "דמשתמיט"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquiresByPulling (pulled usuallyLifted : Bool) := pulled && !usuallyLifted
abbrev flaxNeedsMoving (flax slipsAway : Bool) := flax && slipsAway

theorem textualCase (l : Bool) :
    ((words.drop 17).take 5 = ["הכא", "במאי", "עסקינן", "בשליפי", "רברבי"]) ∧
    (acquiresByPulling true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    ((words.drop 44).take 3 = ["שאני", "פשתן", "דמשתמיט"]) ∧
    (flaxNeedsMoving true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PulledProduceAndLargeBundles
