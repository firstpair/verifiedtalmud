import VerifiedTalmud.Catalog
/-! 16b:13–14. The flag says the service permits the loaves fully; Abaye cites slaughtering one of the two lambs, which does not, and there they disagree. The flag says the improper intent covered all the permitting acts. Rabbi Meir (ר"מ) has karet in any case; the Rabbis only when it covered all. -/
namespace Talmud.PiggulOfOneLamb
open Catalog

def paragraph13 : List String := ["א\"ל", "אביי", "הרי", "שחיטת", "אחד", "מן", "הכבשים", "דעבודה", "שאינה", "מתירתה", "ופליגי"]
def paragraph14 : List String := ["דתנן", "שחט", "אחד", "מן", "הכבשים", "לאכול", "שתי", "חלות", "למחר", "הקטיר", "אחד", "מן", "הבזיכין", "לאכול", "שני", "סדרים", "למחר", "ר\"מ", "אומר", "פגול", "וחייבין", "עליו", "כרת", "וחכ\"א", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]

def words : List String := paragraph13 ++ paragraph14
abbrev karet (p : Person) (allPermitters : Bool) : Bool := if p = «rabbi-meir» then true else allPermitters
abbrev disputedService (p : Person) (permitsFully : Bool) : Bool := decide (p = «abaye») && !permitsFully

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 28).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 9 = ["הרי", "שחיטת", "אחד", "מן", "הכבשים", "דעבודה", "שאינה", "מתירתה", "ופליגי"]) ∧
    (disputedService «abaye» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 7 = ["אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]) ∧
    (karet «rabbi-meir» b = true ∧ karet «abaye» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PiggulOfOneLamb
