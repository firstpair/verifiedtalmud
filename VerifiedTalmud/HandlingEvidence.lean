import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 49a:7. Adda bar Natan and Mar Zutra dispute attribution of a perforation at the point of handling.
MODEL: Compare a default attribution with the counterposition withholding attribution. Distinguish independent proof from location alone.
-/
namespace Talmud.HandlingEvidence
open Catalog

def attributed (judge : Person) (acceptsLocation : Bool) (site proved : Prop) :=
  proved ∨ (judge = «rav-adda-b-natan» ∧ acceptsLocation ∧ site)

theorem diagnostic (s p : Prop) :
    (attributed «rav-adda-b-natan» true s p ∧ ¬ attributed «rav-adda-b-natan» false s p)
      ↔ s ∧ ¬ p := by
  simp [attributed]; grind

theorem recovery (s p : Prop) :
    (∀ b, attributed «rav-adda-b-natan» b s p) ↔ p := by
  constructor
  · intro h; simpa [attributed] using h false
  · intro h b; exact Or.inl h

end Talmud.HandlingEvidence
