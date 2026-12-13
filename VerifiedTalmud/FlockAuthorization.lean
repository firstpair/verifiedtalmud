import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 52a:3-5. Reish Lakish reports Rabbi Yannai’s flock transfer. The Gemara makes delivery equivalent to authorization to pull.
MODEL: Only the acquisition-by-pulling reading. Hold all other conditions fixed and leave open whether the guiding object is the bell or the lead goat.
-/
namespace Talmud.FlockAuthorization
open Catalog

def obtained (v : Person) (words guide pull : Prop) :=
  v=«rabbi-yannai» ∧ (words ∨ guide) ∧ pull

theorem marginal (w g p : Prop) :
    obtained «rabbi-yannai» w g p ∧ ¬obtained «rabbi-yannai» w False p ↔ g ∧ p ∧ ¬w := by
  simp [obtained]; grind

theorem variants (w bell goat p : Prop) :
    ¬(obtained «rabbi-yannai» w bell p ↔ obtained «rabbi-yannai» w goat p) ↔ p ∧ ¬w ∧ ¬(bell ↔ goat) := by
  simp [obtained]; grind

end Talmud.FlockAuthorization
