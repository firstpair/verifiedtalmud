import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22a:12. Yohanan's distinction concerning Abishag.
MODEL: compare the two named applicants only. Test the royal-service
objection, not all conditions of marriage.
-/
namespace Talmud.RoyalStanding
open Catalog

def analogy (subject : Person) (king eligible : Person → Prop) :=
  subject = «abishag» ∧ ∀ x, x = «king-solomon» ∨ x = «adoniah» → (eligible x ↔ king x)

def attribution12 : List String := ["גמ׳", "אמר", "רב", "יעקב", "א\"ר", "יוחנן", "אבישג", "מותרת", "לשלמה", "ואסורה", "לאדניה", "מותרת", "לשלמה", "דמלך", "היה", "ומלך", "משתמש", "בשרביטו", "של", "מלך", "ואסורה", "לאדניה", "דהדיוט", "הוא"]

def participant (p : Person) : Bool :=
  if p = «rav-yaakov-sanhedrin-22a» then decide ((attribution12.drop 2).take 2 = ["רב", "יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 4).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem comparison (k e : Person → Prop) (a : analogy «abishag» k e) :
    (participant «rav-yaakov-sanhedrin-22a» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((e «king-solomon» ∧ ¬e «adoniah») ↔ k «king-solomon» ∧ ¬k «adoniah») := by
  refine ⟨by decide, ?_⟩
  rw [a.2 _ (Or.inl rfl), a.2 _ (Or.inr rfl)]

theorem sharedAttributeFails (k e sibling : Person → Prop)
    (a : analogy «abishag» k e) (s : k «king-solomon») (d : ¬k «adoniah»)
    (h : sibling «king-solomon» = sibling «adoniah») :
    (participant «rav-yaakov-sanhedrin-22a» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬∃ test : Prop → Prop, ∀ x, test (sibling x) ↔ e x) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,p⟩
  obtain ⟨yes,no⟩ := (comparison k e a).2.mpr ⟨s,d⟩
  have := (p _).mpr yes
  rw [h] at this
  exact no ((p _).mp this)

theorem noExtension (x : Person) (s : x ≠ «king-solomon») (d : x ≠ «adoniah») :
    (participant «rav-yaakov-sanhedrin-22a» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (∃ k p q, analogy «abishag» k p ∧ analogy «abishag» k q ∧ p x ∧ ¬q x) := by
  refine ⟨by decide, ?_⟩
  refine ⟨(· = «king-solomon»),fun y => y = «king-solomon» ∨ y = x,(· = «king-solomon»),?_⟩
  unfold analogy
  grind

end Talmud.RoyalStanding
