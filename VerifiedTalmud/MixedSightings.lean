import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MixedSightings
open Catalog
set_option autoImplicit false

def additional (p : Person) (n d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n+d=3 ∧ 0<n ∧ 0<d ∧ d≥2)

def attribution9 : List String := ["אמר", "רב", "יוסף", "תדע", "דאחת", "בלילה", "וב'", "ביום", "מביא", "דהא", "ראייה", "ראשונה", "שכבת", "זרע", "בעלמא", "ואילו", "חזי", "תרתין", "אחרנייתא", "מצטרפי", "להו"]
def attribution10 : List String := ["אמר", "רב", "ששת", "בריה", "דרב", "אידי", "מידי", "איריא", "ראייה", "ראשונה", "של", "זב", "חזייה", "בזמן", "חיובא", "אחת", "בלילה", "כיון", "דלאו", "בזמן", "חיובא", "חזייה", "אי", "לאו", "דאשמעינן", "רבי", "יוחנן", "דמצטרף", "ה\"א", "לא", "תצטרף"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution9.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav-sheshet-b-rav-idi» then decide ((attribution10.drop 1).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  false

theorem criterion (n d : Nat) (x : n+d=3) (a : 0<n) (b : 0<d) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-sheshet-b-rav-idi» = true) ∧
    (additional «rabbi-yochanan-b-napacha» n d ↔ n<d) := by
  refine ⟨by decide, ?_⟩
  unfold additional at *
  grind

theorem transpose (n d : Nat) (x : n+d=3) (a : 0<n) (b : 0<d) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-sheshet-b-rav-idi» = true) ∧
    ((additional «rabbi-yochanan-b-napacha» n d ↔ ¬ additional «rabbi-yochanan-b-napacha» d n) ∧ n≠d) := by
  refine ⟨by decide, ?_⟩
  unfold additional at *
  grind

end Talmud.MixedSightings
