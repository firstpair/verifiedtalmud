import VerifiedTalmud.Catalog
/-! 46a:3–4. The first flag is false for the red cow and true for the heifer whose neck is broken. Rav Yehuda reports from Rav that the heifer is disqualified only once she pulls. -/
namespace Talmud.YokeOnCowAndHeifer
open Catalog

def paragraph3 : List String := ["אלא", "מעתה", "לא", "יהו", "שאר", "עבודות", "פוסלות", "בה"]
def paragraph4 : List String := ["אלמה", "א\"ר", "יהודה", "אמר", "רב", "הניח", "עליה", "עודה", "של", "שקין", "פסולה", "ובעגלה", "עד", "שתמשוך", "שאני", "פרה", "דילפינן", "(דברים", "כא,", "ג)", "עול", "(במדבר", "יט,", "ב)", "עול", "מעגלה"]

def words : List String := paragraph3 ++ paragraph4
abbrev disqualified (heifer burden pulled : Bool) := burden && (!heifer || pulled)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 12).take 2 = ["רב", "הניח"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["לא", "יהו", "שאר", "עבודות", "פוסלות", "בה"]) ∧
    (disqualified false true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 9 = ["הניח", "עליה", "עודה", "של", "שקין", "פסולה", "ובעגלה", "עד", "שתמשוך"]) ∧
    (disqualified true true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.YokeOnCowAndHeifer
