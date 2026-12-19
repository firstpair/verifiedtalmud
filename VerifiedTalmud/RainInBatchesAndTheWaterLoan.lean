import VerifiedTalmud.Catalog
/-! 19b:12–16. Assume fixed milling and kneading losses each time. In the clay analogy require a surplus over the amount absorbed. One more batch increases aggregate loss precisely for positive loss per batch. Nakdimon claims the entire stipulated day. Morning, noon and afternoon demands are all before expiration on that reading. Test the twelve-spring undertaking as a single obligation. -/
namespace Talmud.RainInBatchesAndTheWaterLoan
open Catalog

def paragraph12 : List String := ["שנה", "שגשמיה", "מרובין", "למה", "הוא", "דומה", "לעבד", "שנתן", "לו", "רבו", "פרנסתו", "בבת", "אחת", "נמצאו", "ריחים", "טוחנות", "מן", "הכור", "מה", "שטוחנות", "מן", "הקב", "ונמצאת", "עיסה", "אוכלת", "מן", "הכור", "כמו", "אוכלת", "מן", "הקב"]
def paragraph13 : List String := ["שנה", "שגשמיה", "מועטין", "למה", "הוא", "דומה", "לעבד", "שנתן", "לו", "רבו", "פרנסתו", "מעט", "מעט", "נמצאו", "ריחיים", "מה", "שטוחנות", "מן", "הכור", "טוחנות", "מן", "הקב", "נמצאת", "עיסה", "כמה", "שנאכלת", "מן", "הכור", "אוכלת", "מן", "הקב"]
def paragraph14 : List String := ["ד\"א", "בזמן", "שגשמיה", "מרובין", "למה", "הוא", "דומה", "לאדם", "שמגבל", "את", "הטיט", "אם", "יש", "לו", "מים", "רבים", "מים", "אינן", "כלין", "והטיט", "מגובל", "יפה", "אם", "יש", "לו", "מים", "מועטין", "מים", "כלים", "והטיט", "אינו", "מתגבל", "יפה"]
def paragraph15 : List String := ["ת\"ר", "פעם", "אחת", "עלו", "כל", "ישראל", "לרגל", "לירושלים", "ולא", "היה", "להם", "מים", "לשתות", "הלך", "נקדימון", "בן", "גוריון", "אצל", "אדון", "אחד", "אמר", "לו", "הלויני", "שתים", "עשרה", "מעיינות", "מים", "לעולי", "רגלים", "ואני", "אתן", "לך", "שתים", "עשרה", "עינות", "מים", "ואם", "איני", "נותן", "לך", "הריני", "נותן", "לך", "שתים", "עשרה", "ככר", "כסף", "וקבע", "לו", "זמן"]
def paragraph16 : List String := ["כיון", "שהגיע", "הזמן", "ולא", "ירדו", "גשמים", "בשחרית", "שלח", "לו", "שגר", "לי", "או", "מים", "או", "מעות", "שיש", "לי", "בידך", "שלח", "לו", "עדיין", "יש", "לי", "זמן", "כל", "היום", "כולו", "שלי", "הוא", "בצהרים", "שלח", "לו", "שגר", "לי", "או", "מים", "או", "מעות", "שיש", "לי", "בידך", "שלח", "לו", "עדיין", "יש", "לי", "שהות", "ביום", "במנחה", "שלח", "לו", "שגר", "לי", "או", "מים", "או", "מעות", "שיש", "לי", "בידך", "שלח", "לו", "עדיין", "יש", "לי", "שהות", "ביום", "לגלג", "עליו", "אותו", "אדון", "אמר", "כל", "השנה", "כולה", "לא", "ירדו", "גשמים"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context19bp15 : List String := ["ת\"ר", "פעם", "אחת", "עלו", "כל", "ישראל", "לרגל", "לירושלים", "ולא", "היה", "להם", "מים", "לשתות", "הלך", "נקדימון", "בן", "גוריון", "אצל", "אדון", "אחד", "אמר", "לו", "הלויני", "שתים", "עשרה", "מעיינות", "מים", "לעולי", "רגלים", "ואני", "אתן", "לך", "שתים", "עשרה", "עינות", "מים", "ואם", "איני", "נותן", "לך", "הריני", "נותן", "לך", "שתים", "עשרה", "ככר", "כסף", "וקבע", "לו", "זמן"]
def loss (batches mill dough : Nat) := batches * (mill + dough)
def kneaded (water need : Nat) := need < water
def silver (expired waterReturned : Bool) : Nat := if expired && !waterReturned then 12 else 0
def inPassage (p : Person) : Bool :=
  if p = «nakdimon» then decide ((context19bp15.drop 14).take 3 = ["נקדימון", "בן", "גוריון"]) else
  false

theorem textualCase (n mill dough water need : Nat) :
    ((words.drop 10).take 3 = ["פרנסתו", "בבת", "אחת"] ∧
     (words.drop 41).take 3 = ["פרנסתו", "מעט", "מעט"] ∧
     (words.drop 73).take 11 = ["אם", "יש", "לו", "מים", "רבים", "מים", "אינן", "כלין", "והטיט", "מגובל", "יפה"] ∧
     (words.drop 89).take 6 = ["מים", "כלים", "והטיט", "אינו", "מתגבל", "יפה"]) ∧
    ((loss n mill dough < loss (n+1) mill dough ↔ 0 < mill ∨ 0 < dough) ∧ (kneaded water need ↔ 0 < water - need)) := by
  refine ⟨by decide, ?_⟩
  simp only [loss, Nat.succ_mul, kneaded]
  omega

theorem consequence (expired returned : Bool) :
    (inPassage «nakdimon» = true ∧
     (words.drop 117).take 5 = ["הלויני", "שתים", "עשרה", "מעיינות", "מים"] ∧
     (words.drop 131).take 11 = ["ואם", "איני", "נותן", "לך", "הריני", "נותן", "לך", "שתים", "עשרה", "ככר", "כסף"] ∧
     (words.drop 151).take 1 = ["בשחרית"] ∧
     (words.drop 174).take 1 = ["בצהרים"] ∧
     (words.drop 193).take 1 = ["במנחה"] ∧
     (words.drop 207).take 5 = ["עדיין", "יש", "לי", "שהות", "ביום"]) ∧
    (silver false returned = 0 ∧ (silver expired returned = 12 ↔ expired = true ∧ returned = false)) := by
  refine ⟨by decide, ?_⟩
  cases expired <;> cases returned <;> decide

end Talmud.RainInBatchesAndTheWaterLoan
