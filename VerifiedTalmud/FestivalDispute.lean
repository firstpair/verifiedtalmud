import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FestivalDispute
open Catalog
set_option autoImplicit false

def reading (p : Person) (r d s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → d) ∧ s)

def attribution3 : List String := ["ר'", "זירא", "הוה", "רכיב", "חמרא", "הוה", "קא", "שקיל", "ואזיל", "ר'", "חייא", "בר", "אבין", "בתריה", "אמר", "ליה", "ודאי", "דאמריתו", "משמיה", "דר'", "יוחנן", "הלכה", "כר'", "אליעזר", "ביום", "טוב", "שחל", "להיות", "אחר", "השבת", "אמר", "ליה", "אין"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution3.drop 0).take 2 = ["ר'", "זירא"]) else
  if p = «rav-hiyya-b-avin» then decide ((attribution3.drop 9).take 4 = ["ר'", "חייא", "בר", "אבין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution3.drop 22).take 2 = ["כר'", "אליעזר"]) else
  false

theorem objection (r d s : Prop) (x : reading «rabbi-yochanan-b-napacha» r d s) (h : ¬d) : (participant «rav-zera» = true ∧
     participant «rav-hiyya-b-avin» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬r ∧ ¬(s → d)) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem independence (s : Prop) : (participant «rav-zera» = true ∧
     participant «rav-hiyya-b-avin» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((reading «rabbi-yochanan-b-napacha» False True s ∧ reading «rabbi-yochanan-b-napacha» False False s) ↔ s) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.FestivalDispute
