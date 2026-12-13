import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 89b:8. Rav Ashi’s inferred concern after betrothal is rejected by Rav Ḥaviva.
MODEL: Hold confirmation fixed. Times are strictly after an event when its timestamp is smaller. Compare only the reported cutoffs.
-/
namespace Talmud.RumorTiming
open Catalog

def test (v : Person) (eng wedding report : Nat) := report≤(if v=«rav-ashi» then wedding else eng)

theorem interval (e w r : Nat) :
    (test «rav-ashi» e w r ∧ ¬test «rav-haviva» e w r) ↔ e<r ∧ r≤w := by
  simp [test,«rav-ashi»,«rav-haviva»] at * <;> omega

theorem possible (e w : Nat) :
    (∃ r, test «rav-ashi» e w r ∧ ¬test «rav-haviva» e w r) ↔ e<w := by
  constructor
  · rintro ⟨r,h⟩; rw [interval] at h; omega
  · intro h; exact ⟨w,(interval _ _ _).mpr ⟨h,Nat.le_refl _⟩⟩

end Talmud.RumorTiming
