import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RenterInversion
open Catalog
set_option autoImplicit false

def renter (p : Person) (r m j : Prop) := p=«rabbi-meir» ∧ ((m ↔ r) ∧ (j ↔ ¬r))

def attribution17 : List String := ["גמ׳", "מאן", "תנא", "ארבעה", "שומרים", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "רבי", "מאיר", "היא", "אמר", "ליה", "רבא", "לרב", "נחמן", "מי", "איכא", "דלית", "ליה", "ארבעה", "שומרין", "אמר", "ליה", "הכי", "קאמינא", "לך", "מאן", "תנא", "שוכר", "כנושא", "שכר", "רבי", "מאיר", "היא"]
def attribution18 : List String := ["והא", "רבי", "מאיר", "איפכא", "שמעינן", "ליה", "דתניא", "שוכר", "כיצד", "משלם", "ר'", "מאיר", "אומר", "כשומר", "חנם", "ר'", "יהודה", "אומר", "כשומר", "שכר", "רבה", "בר", "אבוה", "איפכא", "קתני"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution17.drop 6).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((attribution17.drop 9).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rava» then decide ((attribution17.drop 17).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution18.drop 15).take 2 = ["ר'", "יהודה"]) else
  false

theorem version (r m j : Prop) (x : renter «rabbi-meir» r m j) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     «rabbi-meir» ≠ «rabbi-yehudah-b-ilai») ∧
    ((m ↔ ¬j) ∧ (j → ¬r)) := by
  refine ⟨by decide, ?_⟩
  unfold renter at *
  grind

theorem exchange (r m j : Prop) (x : renter «rabbi-meir» r m j) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     «rabbi-meir» ≠ «rabbi-yehudah-b-ilai») ∧
    (renter «rabbi-meir» (¬r) j m ∧ ¬renter «rabbi-meir» (¬r) m j) := by
  refine ⟨by decide, ?_⟩
  unfold renter at *
  grind

end Talmud.RenterInversion
