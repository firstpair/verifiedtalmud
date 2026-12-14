import VerifiedTalmud.Catalog
/-! 31a:14–16. Code a report from any source, even a flying bird, as zero, and the talk of the women who spin by moonlight as one. The flags mark the seclusion and the testimony of one witness to defilement. -/
namespace Talmud.RumourBirdOrSpinners
open Catalog

def paragraph14 : List String := ["מתני׳", "מי", "שקינא", "לאשתו", "ונסתרה", "אפילו", "שמע", "מעוף", "הפורח", "יוציא", "ויתן", "כתובה", "דברי", "רבי", "אליעזר"]
def paragraph15 : List String := ["רבי", "יהושע", "אומר", "עד", "שישאו", "ויתנו", "בה", "מוזרות", "בלבנה"]
def paragraph16 : List String := ["אמר", "עד", "אחד", "אני", "ראיתיה", "שנטמאת", "לא", "היתה", "שותה", "ולא", "עוד", "אלא", "אפילו", "עבד", "אפילו", "שפחה", "הרי", "אלו", "נאמנין", "אף", "לפוסלה", "מכתובתה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev threshold (p : Person) : Option Nat := if p = «rabbi-eliezer-b-hyrcanus» then some 0 else if p = «rabbi-yehoshua-b-hananyah» then some 1 else none
abbrev drinks (secluded witnessOfDefilement : Bool) := secluded && !witnessOfDefilement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 15).take 3 = ["רבי", "יהושע", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 6 = ["עד", "שישאו", "ויתנו", "בה", "מוזרות", "בלבנה"]) ∧
    (threshold «rabbi-eliezer-b-hyrcanus» = some 0 ∧ threshold «rabbi-yehoshua-b-hananyah» = some 1 ∧ threshold «rabbi-eliezer-b-hyrcanus» ≠ threshold «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 6 = ["אני", "ראיתיה", "שנטמאת", "לא", "היתה", "שותה"]) ∧
    (drinks s true = false ∧ (drinks s false = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RumourBirdOrSpinners
