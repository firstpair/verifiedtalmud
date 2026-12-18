import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HospitalityRank
open Catalog
set_option autoImplicit false

def rank (p : Person) (h s : Nat) := p=«rabbi-yochanan-b-napacha» ∧ h=s ∨ p=«rav-dimi-of-nehardea» ∧ s<h

def attribution13 : List String := ["מפני", "האורחין", "וכו':", "א\"ר", "יוחנן", "גדולה", "הכנסת", "אורחין", "כהשכמת", "בית", "המדרש", "דקתני", "מפני", "האורחין", "ומפני", "בטול", "בית", "המדרש", "ורב", "דימי", "מנהרדעא", "אמר", "יותר", "מהשכמת", "בית", "המדרש", "דקתני", "מפני", "האורחין", "והדר", "ומפני", "בטול", "בית", "המדרש", "אמר", "רב", "יהודה", "אמר", "רב", "גדולה", "הכנסת", "אורחין", "מהקבלת", "פני", "שכינה", "דכתיב", "(בראשית", "יח,", "ג)", "ויאמר", "(ה')", "אם", "נא", "מצאתי", "חן", "בעיניך", "אל", "נא", "תעבור", "וגו'", "א\"ר", "אלעזר", "בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "ב\"ו", "אין", "קטן", "יכול", "לומר", "לגדול", "המתן", "עד", "שאבא", "אצלך", "ואילו", "בהקדוש", "ברוך", "הוא", "כתיב", "ויאמר", "(ה')", "אם", "נא", "מצאתי", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution13.drop 35).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution13.drop 37).take 3 = ["אמר", "רב", "גדולה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution13.drop 60).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «abraham» then decide ((attribution13.drop 51).take 5 = ["אם", "נא", "מצאתי", "חן", "בעיניך"]) else
  false

theorem shared (h s : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «abraham» = true) ∧
    ((rank «rabbi-yochanan-b-napacha» h s ∨ rank «rav-dimi-of-nehardea» h s) ↔ s≤h) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-dimi-of-nehardea» := by decide
  unfold rank at *
  grind

theorem divergence (h s : Nat) (x : rank «rabbi-yochanan-b-napacha» h s) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «abraham» = true) ∧
    (¬rank «rav-dimi-of-nehardea» h s ∧ rank «rav-dimi-of-nehardea» (h+1) s) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-dimi-of-nehardea» := by decide
  unfold rank at *
  grind

end Talmud.HospitalityRank
