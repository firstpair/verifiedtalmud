import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PurchaserSequence
open Catalog
set_option autoImplicit false

def waiver (p : Person) (divorced priorRefusal : Prop) :=
  divorced ∨ (p = «rabbi-meir» ∧ priorRefusal)

def cite0 : List String := ["א\"ר", "זירא", "אמר", "רב", "חסדא", "לא", "קשיא", "הא", "ר\"מ", "הא", "ר'", "יהודה"]
def cite1 : List String := ["ורבי", "סתם", "לה", "הכא", "כר\"מ", "וסתם", "לה", "התם", "כר'", "יהודה"]
def cite2 : List String := ["אמר", "רב", "פפא", "בגרושה", "ודברי", "הכל"]
def cite3 : List String := ["רב", "אשי", "אמר", "כולה", "ר\"מ", "היא", "ועד", "כאן", "לא", "קאמר", "ר\"מ", "התם", "אלא", "בשני", "לקוחות", "דאמרי", "לה", "אי", "איתא", "דנחת", "רוח", "עבדת", "לקמא", "איבעי", "לך", "למיעבד", "אבל", "בלוקח", "אחד", "אפילו", "רבי", "מאיר", "מודה", "ומתני'", "דכתב", "ליה", "לאחר"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((cite0.drop 0).take 3 = ["א\"ר", "זירא", "אמר"]) else
  if p = «rav-chisda» then decide ((cite0.drop 2).take 4 = ["אמר", "רב", "חסדא", "לא"]) else
  if p = «rabi» then decide ((cite1.drop 0).take 2 = ["ורבי", "סתם"]) else
  if p = «rav-pappa» then decide ((cite2.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-ashi» then decide ((cite3.drop 0).take 4 = ["רב", "אשי", "אמר", "כולה"]) else
  false

private theorem switch_core (d r : Prop) :
    waiver «rabbi-meir» d r ∧ ¬waiver «rabbi-yehudah-b-ilai» d r ↔ ¬d ∧ r := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold waiver
  grind

theorem switch (d r : Prop) :
    (participant «rav-zera» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabi» = true ∧
     participant «rav-pappa» = true ∧
     participant «rav-ashi» = true) ∧
    (waiver «rabbi-meir» d r ∧ ¬waiver «rabbi-yehudah-b-ilai» d r ↔ ¬d ∧ r) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold waiver
  grind

private theorem diagnostic_core (d r : Prop) :
    waiver «rabbi-meir» d r ∧ ¬waiver «rabbi-meir» d False ↔ ¬d ∧ r := by
  unfold waiver at *
  grind

theorem diagnostic (d r : Prop) :
    (participant «rav-zera» = true ∧
     participant «rav-chisda» = true ∧
     participant «rabi» = true ∧
     participant «rav-pappa» = true ∧
     participant «rav-ashi» = true) ∧
    (waiver «rabbi-meir» d r ∧ ¬waiver «rabbi-meir» d False ↔ ¬d ∧ r) := by
  refine ⟨by decide, ?_⟩
  unfold waiver at *
  grind

end Talmud.PurchaserSequence
