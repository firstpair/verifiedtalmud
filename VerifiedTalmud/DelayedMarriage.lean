import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DelayedMarriage
open Catalog
set_option autoImplicit false

def age (p : Person) (y m : Nat) (o : Prop) := p=«rav-chisda» ∧ (40≤y ∧ y≤m ∧ (40≤m → ¬o))

def attribution12 : List String := ["צדקניות", "הן", "-", "שלא", "נישאו", "אלא", "להגון", "להן", "תני", "רבי", "אליעזר", "בן", "יעקב", "אפילו", "קטנה", "שבהן", "לא", "נשאת", "פחותה", "מארבעים", "שנה"]
def attribution13 : List String := ["איני", "והא", "אמר", "רב", "חסדא", "ניסת", "פחותה", "מבת", "עשרים", "יולדת", "עד", "ששים,", "בת", "עשרים", "יולדת", "עד", "ארבעים,", "בת", "ארבעים", "שוב", "אינה", "יולדת", "אלא", "מתוך", "שצדקניות", "הן", "נעשה", "להן", "נס", "כיוכבד", "דכתיב", "(שמות", "ב,", "א)", "וילך", "איש", "מבית", "לוי", "ויקח", "את", "בת", "לוי"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-bb119b» then decide ((attribution12.drop 9).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  if p = «yokheved» then decide ((attribution13.drop 29).take 1 = ["כיוכבד"]) else
  false

theorem exceptional (y m : Nat) (o : Prop) (x : age «rav-chisda» y m o) : (participant «eliezer-ben-yaakov-bb119b» = true ∧
     participant «yokheved» = true) ∧
    (¬o ∧ m≥40 ∧ ¬(m<20)) := by
  refine ⟨by decide, ?_⟩
  unfold age at *
  grind

theorem margin (y m k : Nat) (o : Prop) (x : age «rav-chisda» y m o) : (participant «eliezer-ben-yaakov-bb119b» = true ∧
     participant «yokheved» = true) ∧
    (age «rav-chisda» (y+k) (m+k) o ∧ (m=40 → y=40)) := by
  refine ⟨by decide, ?_⟩
  unfold age at *
  grind

end Talmud.DelayedMarriage
