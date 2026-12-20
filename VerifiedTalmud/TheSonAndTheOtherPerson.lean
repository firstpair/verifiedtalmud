import VerifiedTalmud.Catalog
/-! 85a:14–15, 85a:18. Use the conduct condition for both rules and model Rav Pineḥas’s repentance case by restored conduct. Compare with an independent rule for striking without that condition. Assume the second qualification for now. Apply Rav Mari’s survival condition to others and the analogy with a dead parent to the son. Restrict the comparison to cursing in the case under discussion. -/
namespace Talmud.TheSonAndTheOtherPerson
open Catalog

def paragraph14 : List String := ["אלא", "אחר", "היינו", "טעמא", "דפטור", "דאמר", "קרא", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור", "בעושה", "מעשה", "עמך"]
def paragraph15 : List String := ["התינח", "קללה", "הכאה", "מנלן", "דמקשינן", "הכאה", "לקללה"]
def paragraph18 : List String := ["אי", "הכי", "בנו", "נמי"]
def context85ap16 : List String := ["אי", "הכי", "בנו", "נמי", "כדאמר", "רב", "פינחס", "בשעשה", "תשובה", "הכא", "נמי", "בשעשה", "תשובה"]
def context85ap17 : List String := ["אי", "הכי", "אחר", "נמי", "אמר", "רב", "מרי", "בעמך", "במקוים", "שבעמך"]
def context85bp1 : List String := ["מידי", "דהוה", "לאחר", "מיתה"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph18

def appliesTo (repented willLive son : Bool) := repented && (willLive || son)

def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas» then decide ((context85ap16.drop 4).take 3 = ["כדאמר", "רב", "פינחס"]) else
  if p = «rav-mari-b-rachel» then decide ((context85ap17.drop 4).take 3 = ["אמר", "רב", "מרי"]) else
  false

theorem analogy (r s : Bool) :
    (inPassage «rav-pinehas» = true ∧
     (words.drop 14).take 3 = ["בעושה", "מעשה", "עמך"] ∧
     (words.drop 21).take 3 = ["דמקשינן", "הכאה", "לקללה"]) ∧
    (appliesTo r true s ≠ true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem parentalException (r w : Bool) :
    (inPassage «rav-pinehas» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (context85bp1.drop 0).take 4 = ["מידי", "דהוה", "לאחר", "מיתה"] ∧
     (words.drop 24).take 4 = ["אי", "הכי", "בנו", "נמי"]) ∧
    (appliesTo r w true ≠ appliesTo r w false ↔ r = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

end Talmud.TheSonAndTheOtherPerson
