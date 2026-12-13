import VerifiedTalmud.Catalog

namespace Talmud.SongIndispensable
open Catalog

/- SOURCE: Arakhin 11a:6.
MODELING: Sound denotes otherwise sufficient service. Test only validity, not whether omission of song is proper. -/

def meir (p : Person) (sound : Prop) (song : Prop) := p=«rabbi-meir» ∧ sound ∧ song

def sages (sound : Prop) := sound

theorem disputeLocus (sound : Prop) (song : Prop) : sages sound ∧ ¬meir «rabbi-meir» sound song ↔ sound ∧ ¬song := by
  unfold meir sages at *
  grind

theorem noRescue (sound : Prop) (song : Prop) : ¬meir «rabbi-meir» sound True → ¬sages sound ∧ ¬meir «rabbi-meir» sound song := by
  unfold meir sages at *
  grind

end Talmud.SongIndispensable
