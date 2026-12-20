import VerifiedTalmud.Catalog
/-! 2b:1, 2b:2–3, 2b:4, 2b:8. Use the example of successive brothers to iterate the same transfer along any finite chain, with no intervening release or new impediment. Assume the first exemption is established. At the brother’s death check earlier death, actual refusal, divorce or discovery of the status listed last. The comparison assumes no independent restriction on the other wife. Following the explanation, exclude refusal and the last status in these three relationships. Only death and divorce remain in this list. For the refusal case record required ḥalitza and permission to marry the surviving brother as a pair. Exercise of refusal is assumed timely. Compare the two outcomes with no other obstacle. -/
namespace Talmud.ExemptionsThroughAnyNumberOfHouses
open Catalog

def paragraph1 : List String := ["ואשת", "אחיו", "שלא", "היה", "בעולמו", "וכלתו", "הרי", "אלו", "פוטרות", "צרותיהן", "וצרות", "צרותיהן", "מן", "החליצה", "ומן", "הייבום", "עד", "סוף", "העולם"]
def paragraph2 : List String := ["וכולן", "אם", "מתו", "או", "מיאנו"]
def paragraph3 : List String := ["או", "נתגרשו", "או", "שנמצאו", "אילונית", "צרותיהן", "מותרות"]
def paragraph4 : List String := ["ואי", "אתה", "יכול", "לומר", "בחמותו", "ובאם", "חמותו", "ובאם", "חמיו", "שנמצאו", "אילונית", "או", "שמיאנו"]
def paragraph8 : List String := ["וכל", "היכולה", "למאן", "ולא", "מיאנה", "צרתה", "חולצת", "ולא", "מתייבמת:"]
def context2bp5 : List String := ["כיצד", "פוטרות", "צרותיהן", "היתה", "בתו", "או", "אחת", "מכל", "העריות", "האלו", "נשואות", "לאחיו", "ולו", "אשה", "אחרת", "ומת", "כשם", "שבתו", "פטורה", "כך", "צרתה", "פטורה", "הלכה", "צרת", "בתו", "ונשאת", "לאחיו", "השני", "ולו", "אשה", "אחרת", "ומת", "כשם", "שצרת", "בתו", "פטורה", "כך", "צרת", "צרתה", "פטורה"]
def context2bp6 : List String := ["אפילו", "הן", "מאה"]
def context2bp7 : List String := ["כיצד", "אם", "מתו", "צרותיהן", "מותרות", "היתה", "בתו", "או", "אחת", "מכל", "העריות", "האלו", "נשואות", "לאחיו", "ולו", "אשה", "אחרת", "מתה", "בתו", "או", "נתגרשה", "ואח\"כ", "מת", "אחיו", "צרתה", "מותרת"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph8

def chain : Nat → Bool → Bool
  | 0, x => x
  | n+1, x => chain n x && x
def released (death refusal divorce priorStatus : Bool) :=
  death || refusal || divorce || priorStatus
def options (canRefuse didRefuse : Bool) :=
  (canRefuse && !didRefuse, didRefuse)

theorem indefiniteChain (n : Nat) :
    ((context2bp5.drop 32).take 8 = ["כשם", "שצרת", "בתו", "פטורה", "כך", "צרת", "צרתה", "פטורה"] ∧
     (context2bp6.drop 0).take 3 = ["אפילו", "הן", "מאה"] ∧
     (words.drop 8).take 11 = ["פוטרות", "צרותיהן", "וצרות", "צרותיהן", "מן", "החליצה", "ומן", "הייבום", "עד", "סוף", "העולם"]) ∧
    (chain n true = true) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => simp [chain, ih]

theorem beforeTheDeath (a b c d : Bool) :
    ((context2bp7.drop 17).take 7 = ["מתה", "בתו", "או", "נתגרשה", "ואח\"כ", "מת", "אחיו"] ∧
     (words.drop 19).take 5 = ["וכולן", "אם", "מתו", "או", "מיאנו"] ∧
     (words.drop 24).take 5 = ["או", "נתגרשו", "או", "שנמצאו", "אילונית"]) ∧
    (released a b c d = false ↔ a = false ∧ b = false ∧ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem limitsOfTheList (a c : Bool) :
    ((words.drop 31).take 9 = ["ואי", "אתה", "יכול", "לומר", "בחמותו", "ובאם", "חמותו", "ובאם", "חמיו"]) ∧
    (released a false c false = true ↔ a = true ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem possibilityIsNotAction :
    ((words.drop 44).take 9 = ["וכל", "היכולה", "למאן", "ולא", "מיאנה", "צרתה", "חולצת", "ולא", "מתייבמת:"]) ∧
    (options true false = (true,false) ∧ options true true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptionsThroughAnyNumberOfHouses
