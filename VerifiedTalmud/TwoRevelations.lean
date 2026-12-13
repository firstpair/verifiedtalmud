import VerifiedTalmud.Catalog

namespace Talmud.TwoRevelations
open Catalog

/- SOURCE: Eruvin 21b:6–7.
MODELING: Ḥisda’s objection assumes the two labels mark different times. Encode a single date for all Torah commands as a logical premise, not a historical chronology. Keep the anonymous respondent anonymous. -/

def once (speaker : Person) (torah : Nat → Prop) (date : Nat → Nat) :=
  speaker = «rav-chisda» ∧ ∀ x y, torah x → torah y → date x = date y

theorem obstruction {t d} (h : once «rav-chisda» t d) {a b : Nat}
    (x : t a) (y : t b) : ¬ (d a < d b ∨ d b < d a) := by
  have := h.2 a b x y
  omega

theorem factor {t d} (h : once «rav-chisda» t d) (old : Nat → Prop)
    (byDate : ∃ p : Nat → Prop, ∀ i, old i ↔ p (d i)) :
    ∀ a b, t a → t b → (old a ↔ old b) := by
  obtain ⟨p,c⟩ := byDate
  intro a b ha hb
  rw [c a,c b,h.2 a b ha hb]

theorem mixedOrigin :
    ∃ t d, once «rav-chisda» t d ∧ t 0 ∧ ¬ t 1 ∧ d 0 < d 1 := by
  exact ⟨(· = 0),id,⟨rfl,fun _ _ x y => x.trans y.symm⟩,rfl,by decide,by decide⟩

end Talmud.TwoRevelations
