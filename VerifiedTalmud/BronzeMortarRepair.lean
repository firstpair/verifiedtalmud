import VerifiedTalmud.Catalog
/-! 10b:12–13. A true flag means the repair of the Alexandrian craftsmen was in place. Count the cymbal and the mortar as one each. David’s verse is applied to them. -/
namespace Talmud.BronzeMortarRepair
open Catalog

def paragraph12 : List String := ["מכתשת", "היתה", "במקדש", "של", "נחושת", "היתה", "ומימות", "משה", "היתה", "והיתה", "מפטמת", "את", "הבשמים", "נתפגמה", "והביאו", "אומנין", "מאלכסנדריא", "של", "מצרים", "ותיקנוה", "ולא", "היתה", "מפטמת", "כמו", "שהיתה", "נטלו", "את", "תיקונה", "והיתה", "מפטמת", "כמו", "שהיתה"]
def paragraph13 : List String := ["אלו", "שני", "כלים", "נשתיירו", "ממקדש", "ראשון", "ונתפגמו", "ולא", "היה", "להם", "ארוכה", "ועליהם", "אמר", "דוד", "(מלכים", "א", "ז,", "מה)", "נחושת", "ממורט", "{דברי", "הימים", "ב", "ד׳:י״ט", "}", "נחושת", "(ממורק)", "ועליהם", "הוא", "אומר", "(עזרא", "ח,", "כז)", "וכלי", "נחשת", "מוצהב", "שנים", "חמודות", "(מזהב)"]

def words : List String := paragraph12 ++ paragraph13
abbrev blendsWell (patched : Bool) := !patched

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 6).take 2 = ["ומימות", "משה"]) else
  if p = «king-david» then decide ((words.drop 45).take 1 = ["דוד"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 25).take 7 = ["נטלו", "את", "תיקונה", "והיתה", "מפטמת", "כמו", "שהיתה"]) ∧
    (blendsWell p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Nat) :
    (inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 32).take 6 = ["אלו", "שני", "כלים", "נשתיירו", "ממקדש", "ראשון"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BronzeMortarRepair
