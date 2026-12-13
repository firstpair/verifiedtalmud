import VerifiedTalmud.Catalog
/-! 50b:5–8. Combine the proposed distinctions in Ravina’s discussion. Among tasks that preserve rather than enhance the tree, the extra restriction ascribed to the festival changes the test precisely for exertion. The proposed analogy with two sorts of hoeing reconciles the apparently conflicting teachings in the sabbatical case exactly when treatment has different purposes. This is the suggested reconciliation in this exchange. -/
namespace Talmud.RavinaAndTheTwoPurposesOfTreeCare
open Catalog

def paragraph5 : List String := ["אמר", "רבינא", "אנא", "לא", "נגר", "אנא", "ולא", "בר", "נגר", "אנא", "ומפרקינא", "לה", "מאי", "קא", "קשיא", "ליה", "אילימא", "מועד", "אשביעית", "קא", "קשיא", "ליה", "מאי", "שנא", "שביעית", "דשרי", "ומ\"ש", "מועד", "דאסור", "מי", "דמי", "שביעית", "מלאכה", "אסר", "רחמנא", "טירחא", "שרי", "מועד", "אפי'", "טירחא", "נמי", "אסור"]
def paragraph6 : List String := ["ואלא", "זיהום", "אגיזום", "קא", "קשיא", "ליה", "מ\"ש", "זיהום", "דשרי", "ומ\"ש", "גיזום", "דאסור", "מי", "דמי", "זיהום", "אוקומי", "אילנא", "ושרי", "גיזום", "אברויי", "אילנא", "ואסור"]
def paragraph7 : List String := ["ואלא", "זיהום", "אזיהום", "קא", "קשיא", "ליה", "דקתני", "מתליעין", "ומזהמין", "בשביעית", "ורמינהי", "מזהמין", "את", "הנטיעות", "וכורכין", "אותן", "וקוטמין", "אותן", "ועושין", "להם", "בתים", "ומשקין", "אותן", "עד", "ר\"ה", "עד", "ר\"ה", "אין", "בשביעית", "לא"]
def paragraph8 : List String := ["ודלמא", "כדרב", "עוקבא", "בר", "חמא", "דאמר", "רב", "עוקבא", "בר", "חמא", "תרי", "קשקושי", "הוו", "חד", "לאברויי", "אילנא", "ואסור", "וחד", "לסתומי", "פילי", "ושרי", "ה\"נ", "תרי", "זיהמומי", "הוי", "חד", "לאוקומי", "אילני", "ושרי", "וחד", "לאברויי", "אילני", "ואסור"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def fits (improves festival exertion : Bool) := !improves && !(festival && exertion)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (g e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 31).take 11 = ["שביעית", "מלאכה", "אסר", "רחמנא", "טירחא", "שרי", "מועד", "אפי'", "טירחא", "נמי", "אסור"] ∧
     (words.drop 56).take 4 = ["זיהום", "אוקומי", "אילנא", "ושרי"]) ∧
    (fits g false e ≠ fits g true e ↔ g = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (a b e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 71).take 3 = ["מתליעין", "ומזהמין", "בשביעית"] ∧
     (words.drop 89).take 5 = ["עד", "ר\"ה", "אין", "בשביעית", "לא"] ∧
     (words.drop 119).take 8 = ["חד", "לאוקומי", "אילני", "ושרי", "וחד", "לאברויי", "אילני", "ואסור"]) ∧
    (fits a false e ≠ fits b false e ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases e <;> decide

end Talmud.RavinaAndTheTwoPurposesOfTreeCare
