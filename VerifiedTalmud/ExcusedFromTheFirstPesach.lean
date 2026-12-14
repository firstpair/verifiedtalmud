import VerifiedTalmud.Catalog
/-! 92b:4–5. The flags record whether the person was excused by impurity or a distant journey and whether he missed both Pesaḥ offerings. The excused are exempt from karet; the others are liable. The flags record whether the ruling follows Rav Naḥman and whether the offering was brought on his behalf. Rav Naḥman: the Torah spared him, and if he did it he is blessed. Rav Sheshet: the Torah set him aside like one who is impure. -/
namespace Talmud.ExcusedFromTheFirstPesach
open Catalog

def paragraph4 : List String := ["מתני׳", "מי", "שהיה", "טמא", "או", "בדרך", "רחוקה", "ולא", "עשה", "את", "הראשון", "יעשה", "את", "השני", "שגג", "או", "נאנס", "ולא", "עשה", "את", "הראשון", "יעשה", "את", "השני", "א\"כ", "למה", "נאמר", "טמא", "או", "שהי'", "בדרך", "רחוקה", "שאלו", "פטורין", "מהכרת", "ואלו", "חייבין", "בהכרת:"]
def paragraph5 : List String := ["גמ׳", "איתמר", "היה", "בדרך", "רחוקה", "ושחטו", "וזרקו", "עליו", "רב", "נחמן", "אמר", "הורצה", "רב", "ששת", "אמר", "לא", "הורצה", "רב", "נחמן", "אמר", "הורצה", "מיחס", "הוא", "דחס", "רחמנא", "עליו", "ואי", "עביד", "תבא", "עליו", "ברכה", "ורב", "ששת", "אמר", "לא", "הורצה", "מידחא", "דחייה", "רחמנא", "כטמא"]

def words : List String := paragraph4 ++ paragraph5
abbrev karet (excused missedBoth : Bool) := !excused && missedBoth
abbrev accepted (nahmanView offeredForHim : Bool) := nahmanView && offeredForHim

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 46).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 50).take 3 = ["רב", "ששת", "אמר"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 32).take 6 = ["שאלו", "פטורין", "מהכרת", "ואלו", "חייבין", "בהכרת:"]) ∧
    (karet e m = true ↔ e = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 59).take 10 = ["מיחס", "הוא", "דחס", "רחמנא", "עליו", "ואי", "עביד", "תבא", "עליו", "ברכה"]) ∧
    (accepted n true = n ∧ accepted n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ExcusedFromTheFirstPesach
