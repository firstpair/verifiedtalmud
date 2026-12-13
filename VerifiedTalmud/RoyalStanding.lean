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

theorem comparison (k e : Person → Prop) (a : analogy «abishag» k e) :
    (e «king-solomon» ∧ ¬e «adoniah») ↔ k «king-solomon» ∧ ¬k «adoniah» := by
  rw [a.2 _ (Or.inl rfl), a.2 _ (Or.inr rfl)]

theorem sharedAttributeFails (k e sibling : Person → Prop)
    (a : analogy «abishag» k e) (s : k «king-solomon») (d : ¬k «adoniah»)
    (h : sibling «king-solomon» = sibling «adoniah») :
    ¬∃ test : Prop → Prop, ∀ x, test (sibling x) ↔ e x := by
  rintro ⟨f,p⟩
  obtain ⟨yes,no⟩ := (comparison k e a).mpr ⟨s,d⟩
  have := (p _).mpr yes
  rw [h] at this
  exact no ((p _).mp this)

theorem noExtension (x : Person) (s : x ≠ «king-solomon») (d : x ≠ «adoniah») :
    ∃ k p q, analogy «abishag» k p ∧ analogy «abishag» k q ∧ p x ∧ ¬q x := by
  refine ⟨(· = «king-solomon»),fun y => y = «king-solomon» ∨ y = x,(· = «king-solomon»),?_⟩
  unfold analogy
  grind

end Talmud.RoyalStanding
