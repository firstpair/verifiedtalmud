import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 28b:5-10. Rav Safra explains how Rav Nahman’s public description of a cloak can still leave the claimant’s proof insufficient.
MODEL: Compare an ordinary sign with a distinctive one, even when the type is already known. Require a nonfraudulent claimant throughout.
-/
namespace Talmud.CloakDescriptionEvidence
open Catalog

def test (v w : Person) (r d s f : Prop) := v=«rav-safra» ∧ w=«rav-nachman-b-yaakov» ∧ (¬f ∧ (d ∨ ¬r ∧ s))

theorem criterion (d s f : Prop) :
    test «rav-safra» «rav-nachman-b-yaakov» False d s f ∧ ¬test «rav-safra» «rav-nachman-b-yaakov» True d s f ↔ ¬f ∧ s ∧ ¬d := by
  simp [test,«rav-safra»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (r s f : Prop) :
    test «rav-safra» «rav-nachman-b-yaakov» r True s f ∧ ¬test «rav-safra» «rav-nachman-b-yaakov» r False s f ↔ ¬f ∧ (r ∨ ¬s) := by
  simp [test,«rav-safra»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.CloakDescriptionEvidence
