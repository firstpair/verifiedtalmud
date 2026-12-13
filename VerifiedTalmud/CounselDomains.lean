import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 59a:6. Rav Pappa challenges a broad statement with a proverb. Two answers separate household from general matters or worldly from religious matters.
MODEL: Compare only these contextual readings of the proverb. Treat household affairs as worldly without prescribing conduct.
-/
namespace Talmud.CounselDomains
open Catalog

def test (v : Person) (household worldly broad : Prop) := v=«rav-pappa» ∧ ((broad ∧ worldly) ∨ (¬broad ∧ household))

theorem criterion (h w : Prop) (hh : h → w) :
    (test «rav-pappa» h w False → test «rav-pappa» h w True) ∧ ((test «rav-pappa» h w False ↔ test «rav-pappa» h w True) ↔ (w → h)) := by
  simp [test] at * <;> grind

theorem boundary (h w : Prop) :
    (∃ b : Prop, test «rav-pappa» h w b ∧ ¬test «rav-pappa» h w (¬b)) ↔ ¬(h ↔ w) := by
  constructor
  · rintro ⟨b,k⟩
    simp [test] at * <;> grind
  · intro k
    exact ⟨w,by simp [test] at * <;> grind⟩

end Talmud.CounselDomains
