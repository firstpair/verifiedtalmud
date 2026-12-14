import VerifiedTalmud.Catalog
/-! 10a:11–12. The first flag says the brothers are legitimate, the second that the case is taught in Levi’s baraita. The mishna speaks only of legitimate brothers; Levi’s baraita examines further cases. Rav Kahana, who answers Rav Ashi, is left unnamed under the project’s rule. The first flag says she was his father’s wife, the second that she then married his paternal brother, who died. Then she does not exempt her rival; otherwise she may. -/
namespace Talmud.LevisMotherWhoDoesNotExemptHerRival
open Catalog

def paragraph11 : List String := ["א\"ל", "באחותה", "דהתירא", "קמיירי", "באחותה", "דאיסורא", "לא", "קמיירי", "ואף", "על", "פי", "כן", "בדקה", "לוי", "במתני'"]
def paragraph12 : List String := ["דתני", "לוי", "אמו", "פעמים", "פוטרת", "צרתה", "ופעמים", "אינה", "פוטרת", "צרתה", "כיצד", "היתה", "אמו", "נשואת", "אביו", "ונשאת", "לאחיו", "מאביו", "ומת", "זו", "היא", "אמו", "שאין", "פוטרת", "צרתה"]

def words : List String := paragraph11 ++ paragraph12
abbrev covered (legitimateBrothers leviBaraita : Bool) : Bool := legitimateBrothers || leviBaraita
abbrev exempts (marriedToFather remarriedToHisBrother : Bool) : Bool := !(marriedToFather && remarriedToHisBrother)

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 12).take 2 = ["בדקה", "לוי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 1).take 7 = ["באחותה", "דהתירא", "קמיירי", "באחותה", "דאיסורא", "לא", "קמיירי"]) ∧
    (covered true l = true ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (x : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 34).take 6 = ["זו", "היא", "אמו", "שאין", "פוטרת", "צרתה"]) ∧
    (exempts true true = false ∧ exempts true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LevisMotherWhoDoesNotExemptHerRival
