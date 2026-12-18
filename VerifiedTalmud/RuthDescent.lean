import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RuthDescent
open Catalog

/- SOURCE: Sanhedrin 105b:12.
MODELING: Generation indices in Yose bar Huna’s lineage, with Eglon the grandson of Balaq and Ruth his daughter. No claim about elapsed years. -/

def line (p : Person) (ancestor : Nat) (eglonGen : Nat) (ruthGen : Nat) := p=«ruth» ∧ eglonGen=ancestor+2 ∧ ruthGen=eglonGen+1

def attribution12 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "לעולם", "יעסוק", "אדם", "בתורה", "ובמצוה", "אפילו", "שלא", "לשמה", "שמתוך", "שלא", "לשמה", "בא", "לשמה", "שבשכר", "ארבעים", "ושתים", "קרבנות", "שהקריב", "בלק", "זכה", "ויצאה", "ממנו", "רות", "א\"ר", "יוסי", "בר", "הונא", "רות", "בתו", "של", "עגלון", "בן", "בנו", "של", "בלק", "מלך", "מואב", "היתה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution12.drop 3).take 3 = ["אמר", "רב", "לעולם"]) else
  if p = «balaq» then decide ((attribution12.drop 22).take 2 = ["שהקריב", "בלק"]) else
  if p = «eglon» then decide ((attribution12.drop 35).take 1 = ["עגלון"]) else
  if p = «yose-bar-huna-ruth» then decide ((attribution12.drop 29).take 3 = ["יוסי", "בר", "הונא"]) else
  false

theorem generationGap (ancestor : Nat) (eglonGen : Nat) (ruthGen : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «balaq» = true ∧
     participant «eglon» = true ∧
     participant «yose-bar-huna-ruth» = true) ∧
    (line «ruth» ancestor eglonGen ruthGen → ruthGen=ancestor+3) := by
  refine ⟨by decide, ?_⟩
  unfold line at *
  grind

theorem recoverIntermediate (ancestor : Nat) (eglonGen : Nat) (ruthGen : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «balaq» = true ∧
     participant «eglon» = true ∧
     participant «yose-bar-huna-ruth» = true) ∧
    (line «ruth» ancestor eglonGen ruthGen → ruthGen-1=eglonGen ∧ eglonGen-ancestor=2) := by
  refine ⟨by decide, ?_⟩
  unfold line at *
  grind

end Talmud.RuthDescent
