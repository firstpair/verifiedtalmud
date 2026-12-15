import VerifiedTalmud.Catalog
/-! 5b:10–11. Compare two necessary conditions in this proposed interpretation of the selection for the ark. Parameterize the disputed ability to reproduce and leave the dispute open. -/
namespace Talmud.TwoExclusionsForTheArk
open Catalog

def paragraph10 : List String := ["דא\"ר", "אלעזר", "מנין", "למחוסר", "אבר", "דאסור", "לבני", "נח", "דכתיב", "(בראשית", "ו,", "יט)", "ומכל", "החי", "מכל", "בשר", "שנים", "מכל", "וגו'", "אמרה", "תורה", "הבא", "בהמה", "שחיין", "ראשי", "אברים", "שלה"]
def paragraph11 : List String := ["האי", "מיבעי", "ליה", "למעוטי", "טריפה", "דלא", "טריפה", "מלחיות", "זרע", "נפקא", "הניחא", "למאן", "דאמר", "טריפה", "אינה", "יולדת"]

def words : List String := paragraph10 ++ paragraph11
abbrev passes (intact fertile : Bool) := intact && fertile
abbrev seedExcludes (tereifa canReproduce : Bool) := tereifa && !canReproduce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase (i f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 6 = ["מנין", "למחוסר", "אבר", "דאסור", "לבני", "נח"] ∧
     (words.drop 21).take 6 = ["הבא", "בהמה", "שחיין", "ראשי", "אברים", "שלה"]) ∧
    (passes i f ≠ f ↔ f = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 4 = ["טריפה", "מלחיות", "זרע", "נפקא"] ∧
     (words.drop 37).take 6 = ["הניחא", "למאן", "דאמר", "טריפה", "אינה", "יולדת"]) ∧
    (seedExcludes true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoExclusionsForTheArk
