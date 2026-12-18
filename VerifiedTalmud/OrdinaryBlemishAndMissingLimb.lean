import VerifiedTalmud.Catalog
import VerifiedTalmud.NoahsCompanionsAndPreservingSeed
/-! 116a:1–4. For Noah’s offerings assume a pure, otherwise comparable animal with intact limbs and reproductive capacity. Compare only sex and ordinary blemish with the usual animal burnt offering. Hold other likeness conditions fixed in the continuation model. The first answer treats a tereifa as unable to reproduce. Paragraph 5 subsequently tests the opposing view. -/
namespace Talmud.OrdinaryBlemishAndMissingLimb
open Catalog

def paragraph1 : List String := ["זכרים", "ונקבות", "תמימין", "ובעלי", "מומין", "(דאמר", "מר", "תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות"]
def paragraph2 : List String := ["ואיתקש", "בהמה", "לעוף"]
def paragraph3 : List String := ["תמימין", "ובעלי", "מומין)", "לאפוקי", "מחוסר", "אבר", "דלא", "א\"ר", "אלעזר", "מנין", "למחוסר", "אבר", "שנאסר", "לבני", "נח", "ת\"ל", "(בראשית", "ו,", "יט)", "ומכל", "החי", "מכל", "בשר", "אמרה", "תורה", "הבא", "בהמה", "שחיין", "ראשי", "איברין", "שלה"]
def paragraph4 : List String := ["ודילמא", "למעוטי", "טריפה", "ההוא", "מלחיות", "זרע", "נפקא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev ordinary1474 (male sound : Bool) := male && sound
abbrev early1474 (limbs fertile : Bool) := Talmud.NoahsCompanionsAndPreservingSeed.admit134 limbs fertile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «noah» then decide ((words.drop 31).take 1 = ["נח"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «noah» = true ∧
     (words.drop 7).take 7 = ["תמות", "וזכרות", "בבהמה", "ואין", "תמות", "וזכרות", "בעופות"] ∧
     (words.drop 14).take 3 = ["ואיתקש", "בהמה", "לעוף"]) ∧
    (early1474 true true ≠ ordinary1474 m s ↔ m = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (l f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «noah» = true ∧
     (words.drop 20).take 4 = ["לאפוקי", "מחוסר", "אבר", "דלא"] ∧
     (words.drop 42).take 6 = ["הבא", "בהמה", "שחיין", "ראשי", "איברין", "שלה"] ∧
     (words.drop 51).take 4 = ["ההוא", "מלחיות", "זרע", "נפקא"]) ∧
    (early1474 l f ≠ f ↔ l = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.OrdinaryBlemishAndMissingLimb
