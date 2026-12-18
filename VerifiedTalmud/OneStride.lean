import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OneStride
open Catalog
set_option autoImplicit false

def redeem (p : Person) (i : Prop) (d : Nat) := p=«rav-bivi» ∧ (i ∨ 0<d)

def attribution9 : List String := ["דאמר", "ר\"א", "מנין", "למעשר", "שני", "שנטמא", "שפודין", "אותו", "אפילו", "בירושלים", "ת\"ל", "(דברים", "יד,", "כד)", "כי", "לא", "תוכל", "שאתו", "ואין", "שאת", "אלא", "אכילה", "שנאמר", "(בראשית", "מג,", "לד)", "וישא", "משאות", "מאת", "פניו"]
def attribution10 : List String := ["א\"ר", "ביבי", "א\"ר", "אסי", "מנין", "למעשר", "שני", "טהור", "שפודין", "אותו", "אפילו", "בפסיעה", "אחת", "חוץ", "לחומה", "שנאמר", "כי", "לא", "תוכל", "שאתו", "האי", "מבעי", "ליה", "לכדרבי", "אליעזר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution9.drop 1).take 1 = ["ר\"א"]) else
  if p = «rav-assi» then decide ((attribution10.drop 2).take 2 = ["א\"ר", "אסי"]) else
  false

theorem distance (i : Prop) (d k : Nat) (x : 0<d) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-assi» = true) ∧
    (redeem «rav-bivi» i d ∧ redeem «rav-bivi» i (d+k)) := by
  refine ⟨by decide, ?_⟩
  unfold redeem at *
  grind

theorem change (i : Prop) (d : Nat) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-assi» = true) ∧
    (¬(redeem «rav-bivi» i d ↔ redeem «rav-bivi» (¬i) d) ↔ d=0) := by
  refine ⟨by decide, ?_⟩
  unfold redeem at *
  grind

end Talmud.OneStride
