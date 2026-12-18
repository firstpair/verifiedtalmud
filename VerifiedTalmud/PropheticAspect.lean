import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PropheticAspect
open Catalog
set_option autoImplicit false

def contrast (p : Person) (t e r : Nat) := p=«eldad-and-medad» ∧ (e<t ∧ t≤r)

def attribution11 : List String := ["רב", "נחמן", "אמר", "על", "עסקי", "גוג", "ומגוג", "היו", "מתנבאין", "שנאמר", "(יחזקאל", "לח,", "יז)", "כה", "אמר", "ה'", "אלהים", "האתה", "הוא", "אשר", "דברתי", "בימים", "קדמונים", "ביד", "עבדי", "נביאי", "ישראל", "הנבאים", "בימים", "ההם", "שנים", "להביא", "אותך", "עליהם", "וגו'", "אל", "תיקרי", "שנים", "אלא", "שנים", "ואיזו", "הן", "שנים", "נביאים", "שנתנבאו", "בפרק", "אחד", "נבואה", "אחת", "הוי", "אומר", "אלדד", "ומידד"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution11.drop 0).take 2 = ["רב", "נחמן"]) else
  if p = «gog-of-magog» then decide ((attribution11.drop 5).take 1 = ["גוג"]) else
  if p = «magog» then decide ((attribution11.drop 6).take 1 = ["ומגוג"]) else
  if p = «ezekiel» then decide ((attribution11.drop 10).take 1 = ["(יחזקאל"]) else
  false

theorem duration (t e r : Nat) (h : contrast «eldad-and-medad» t e r) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «gog-of-magog» = true ∧
     participant «magog» = true ∧
     participant «ezekiel» = true) ∧
    (e<r ∧ e+1≤r) := by
  refine ⟨by decide, ?_⟩
  unfold contrast at *
  grind

theorem observation (t e r : Nat) (h : contrast «eldad-and-medad» t e r) (u : Nat) (k : t≤u) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «gog-of-magog» = true ∧
     participant «magog» = true ∧
     participant «ezekiel» = true) ∧
    (contrast «eldad-and-medad» u e r ↔ u≤r) := by
  refine ⟨by decide, ?_⟩
  unfold contrast at *
  grind

end Talmud.PropheticAspect
