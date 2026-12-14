import VerifiedTalmud.Catalog
/-! 34a:10–12. The fifty is the damage in the teaching; eighty stands for a larger loss at the time of trial. The flag records that the animal weakened because of the blow and not because of work. -/
namespace Talmud.OxImprovedOrWeakened
open Catalog

def paragraph10 : List String := ["אמר", "רב", "פפא", "רישא", "משכחת", "לה", "בין", "דפטמה", "פטומי", "בין", "דשבחא", "ממילא", "ואצטריך", "לאשמועינן", "דהיכא", "דשבחא", "ממילא", "נותן", "לו", "כשעת", "הנזק", "סיפא", "לא", "משכחת", "לה", "אלא", "כשפטמו"]
def paragraph11 : List String := ["כחש", "כשעת", "העמדה", "בדין", "כחש", "מחמת", "מאי", "אילימא", "דכחשא", "מחמת", "מלאכה", "לימא", "ליה", "את", "מכחשת", "ואנא", "יהיבנא"]
def paragraph12 : List String := ["אמר", "רב", "אשי", "דכחש", "מחמת", "מכה", "דא\"ל", "קרנא", "דתורך", "קבירא", "ביה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev assessed (improved : Bool) (atDamage atTrial : Nat) : Nat := if improved then atDamage else atTrial
abbrev chargeable (weakenedByBlow : Bool) := weakenedByBlow

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 45).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 7 = ["דהיכא", "דשבחא", "ממילא", "נותן", "לו", "כשעת", "הנזק"]) ∧
    (assessed true 50 80 = 50 ∧ assessed false 50 80 = 80) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 47).take 3 = ["דכחש", "מחמת", "מכה"]) ∧
    (chargeable b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OxImprovedOrWeakened
