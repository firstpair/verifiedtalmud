import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BindingPurpose
open Catalog
set_option autoImplicit false

def permission (p : Person) (d i : Prop) := d ∧ (p=«rav» ∨ p=«shmuel-(amora)» ∧ i)

def attribution8 : List String := ["ואיכא", "דמתני", "לה", "אהא", "עזים", "יוצאות", "צרורות", "ליבש", "אבל", "לא", "לחלב", "משום", "ר'", "יהודה", "בן", "בתירא", "אמרו", "כך", "הלכה", "אבל", "מי", "מפיס", "איזו", "ליבש", "ואיזו", "לחלב", "ומתוך", "שאין", "מכירים", "אחד", "זה", "ואחד", "זה", "אסור", "אמר", "שמואל", "ואמרי", "לה", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "יהודה", "בן", "בתירא", "כי", "אתא", "רבין", "אמר", "ר\"י", "הלכה", "כת\"ק:"]

def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((attribution8.drop 11).take 5 = ["משום", "ר'", "יהודה", "בן", "בתירא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution8.drop 39).take 2 = ["רב", "יהודה"]) else
  if p = «ravin» then decide ((attribution8.drop 50).take 1 = ["רבין"]) else
  false

theorem unclear (d : Prop) : (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «ravin» = true) ∧
    ((permission «rav» d False ∧ ¬permission «shmuel-(amora)» d False) ↔ d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permission at *
  grind

theorem robust (d i : Prop) (x : permission «shmuel-(amora)» d i) : (participant «yehuda-ben-beteira-unspecified» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «ravin» = true) ∧
    (permission «rav» d i ∧ ¬permission «shmuel-(amora)» (¬d) i) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold permission at *
  grind

end Talmud.BindingPurpose
