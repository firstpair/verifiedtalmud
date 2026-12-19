import VerifiedTalmud.Catalog
/-! 101b:13–17. Count whole years from the first promise. The first obligation follows the daughter to her mother. If the second marriage starts later, the overlap ends five years from the first promise unless the first obligation expressly depends on staying together. Count only the two contractual shares. When the daughter marries her own husband supplies food. Model recourse against encumbered assets if unencumbered assets fall short, distinguishing her creditor status from ordinary daughters’ support. -/
namespace Talmud.TwoIndependentPromisesForTheDaughter
open Catalog

def paragraph13 : List String := ["מתני׳", "הנושא", "את", "האשה", "ופסקה", "עמו", "כדי", "שיזון", "את", "בתה", "חמש", "שנים", "חייב", "לזונה", "חמש", "שנים"]
def paragraph14 : List String := ["ניסת", "לאחר", "ופסקה", "עמו", "כדי", "שיזון", "את", "בתה", "חמש", "שנים", "חייב", "לזונה", "חמש", "שנים", "לא", "יאמר", "הראשון", "לכשתבא", "אצלי", "אזונה", "אלא", "מוליך", "לה", "מזונותיה", "למקום", "שאמה"]
def paragraph15 : List String := ["וכן", "לא", "יאמרו", "שניהם", "הרי", "אנו", "זנין", "אותה", "כאחד", "אלא", "אחד", "זנה", "ואחד", "נותן", "לה", "דמי", "מזונות"]
def paragraph16 : List String := ["ניסת", "הבעל", "נותן", "לה", "מזונות", "והן", "נותנין", "לה", "דמי", "מזונות", "מתו", "בנותיהן", "ניזונות", "מנכסים", "בני", "חורין", "והיא", "ניזונת", "מנכסים", "משועבדים", "מפני", "שהיא", "כבעלת", "חוב"]
def paragraph17 : List String := ["הפקחים", "היו", "כותבים", "ע\"מ", "שאזון", "את", "בתך", "חמש", "שנים", "כל", "זמן", "שאת", "עמי:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def due (start year : Nat) (limited together : Bool) := start ≤ year ∧ year < start + 5 ∧ (limited = false ∨ together = true)
def material (married : Bool) : Nat := if married then 0 else 1
def money (married : Bool) : Nat := if married then 2 else 1
def encumbered (creditor freeInsufficient : Bool) := creditor && freeInsufficient

theorem textualCase (y later : Nat) (limited : Bool) :
    ((words.drop 6).take 10 = ["כדי", "שיזון", "את", "בתה", "חמש", "שנים", "חייב", "לזונה", "חמש", "שנים"] ∧
     (words.drop 16).take 10 = ["ניסת", "לאחר", "ופסקה", "עמו", "כדי", "שיזון", "את", "בתה", "חמש", "שנים"] ∧
     (words.drop 37).take 5 = ["מוליך", "לה", "מזונותיה", "למקום", "שאמה"] ∧
     (words.drop 86).take 10 = ["ע\"מ", "שאזון", "את", "בתך", "חמש", "שנים", "כל", "זמן", "שאת", "עמי:"]) ∧
    ((due 0 y limited false ∧ due later y false true) ↔ limited = false ∧ later ≤ y ∧ y < 5) := by
  refine ⟨by decide, ?_⟩
  cases limited <;> simp [due] <;> omega

theorem consequence (married short : Bool) :
    ((words.drop 52).take 7 = ["אחד", "זנה", "ואחד", "נותן", "לה", "דמי", "מזונות"] ∧
     (words.drop 59).take 10 = ["ניסת", "הבעל", "נותן", "לה", "מזונות", "והן", "נותנין", "לה", "דמי", "מזונות"] ∧
     (words.drop 75).take 8 = ["והיא", "ניזונת", "מנכסים", "משועבדים", "מפני", "שהיא", "כבעלת", "חוב"]) ∧
    (material married + money married = 2 ∧ (money married = 2 ↔ married = true) ∧ (encumbered true short ≠ encumbered false short ↔ short = true)) := by
  refine ⟨by decide, ?_⟩
  cases married <;> cases short <;> decide

end Talmud.TwoIndependentPromisesForTheDaughter
