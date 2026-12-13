import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 80b:3-4. Ḥiyya bar Ashi permits the side post. Reish Lakish also permits the beam.
MODEL: Assume the asheira material and all other requirements fixed. Count requests requiring a beam separately from posts alone.
-/
namespace Talmud.PostAndBeam
open Catalog

def permits (v : Person) (beam : Prop) :=
  beam → v=«rabbi-shimon-b-lakish»

theorem observe (b : Prop) :
    permits «rabbi-shimon-b-lakish» b ∧ ¬permits «rav-chiya-b-ashi» b ↔ b := by
  simp [permits,«rabbi-shimon-b-lakish»,«rav-chiya-b-ashi»]

theorem batch (a b : Prop) :
    permits «rav-chiya-b-ashi» (a∨b) ↔ permits «rav-chiya-b-ashi» a ∧ permits «rav-chiya-b-ashi» b := by
  simp [permits] <;> grind

end Talmud.PostAndBeam
