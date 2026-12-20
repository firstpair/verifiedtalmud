import VerifiedTalmud.Catalog
/-! 33b:1–2, 33b:6–7. Distinguish the three people assisting the High Priest from his fellow priests entering as a group after the curtain is lifted and the appointed priest bows. Use successive event times. After the deputy’s assistance on the ramp, distinguish laying hands, throwing personally and having others throw, in that order in the triple. Exactly one party throws. -/
namespace Talmud.WhoSupportsWhomOnTheRamp
open Catalog

def paragraph1 : List String := ["א", "בזמן", "שכ\"ג", "נכנס", "להשתחות", "שלשה", "אוחזין", "בו", "אחד", "בימינו", "ואחד", "בשמאלו", "ואחד", "באבנים", "טובות"]
def paragraph2 : List String := ["וכיון", "ששמע", "הממונה", "קול", "רגליו", "של", "כ\"ג", "שהוא", "יוצא", "הגביה", "לו", "את", "הפרוכת", "נכנס", "(יוצא)", "והשתחוה", "ויצא", "נכנסו", "אחיו", "הכהנים", "השתחוו", "ויצאו:"]
def paragraph6 : List String := ["ג", "בזמן", "שכ\"ג", "רוצה", "להקטיר", "היה", "עולה", "בכבש", "והסגן", "בימינו", "הגיע", "למחצית", "הכבש", "אחז", "הסגן", "בימינו", "והעלהו"]
def paragraph7 : List String := ["והושיט", "לו", "הראשון", "הראש", "והרגל", "וסמך", "עליהן", "וזרקן", "הושיט", "השני", "לראשון", "שתי", "הידים", "נותנן", "לכהן", "גדול", "וסמך", "עליהן", "וזרקן", "נשמט", "השני", "והלך", "לו", "וכך", "היו", "מושיטין", "לו", "שאר", "כל", "האברין", "והוא", "סומך", "עליהן", "וזורקן", "ובזמן", "שהוא", "רוצה", "הוא", "סומך", "ואחרים", "זורקין"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7

def actions (delegates : Bool) := (true, !delegates, delegates)

theorem orderOfBowing (high officer groupTime : Nat) :
    ((words.drop 5).take 3 = ["שלשה", "אוחזין", "בו"] ∧
     (words.drop 32).take 5 = ["נכנסו", "אחיו", "הכהנים", "השתחוו", "ויצאו:"]) ∧
    (high < officer → officer < groupTime → high + 2 ≤ groupTime) := by
  refine ⟨by decide, ?_⟩
  omega

theorem delegatingTheThrow (d : Bool) :
    ((words.drop 47).take 6 = ["הגיע", "למחצית", "הכבש", "אחז", "הסגן", "בימינו"] ∧
     (words.drop 88).take 7 = ["ובזמן", "שהוא", "רוצה", "הוא", "סומך", "ואחרים", "זורקין"]) ∧
    ((actions d).1 = true ∧ (actions d).2.1 ≠ (actions d).2.2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhoSupportsWhomOnTheRamp
