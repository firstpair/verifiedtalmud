import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:7:2. Giddul bar Benjamin reports Rav on reciprocal contradiction where a woman's testimony is admitted alongside a man's.
MODEL: Compare individual witnesses. The later two-versus-one example differs between Hebrew and English, so no numerical majority rule is assumed.
-/
namespace Talmud.TestimonySymmetry
open Catalog

def consistent (a b : Person) (m w : Prop) :=
  a=«giddul-b-benjamin» ∧ b=«rav» ∧ ¬(m ∧ ¬w) ∧ ¬(w ∧ ¬m)

theorem criterion (m w : Prop) :
    consistent «giddul-b-benjamin» «rav» m w ↔ (m ↔ w) := by
  simp [consistent]; grind

theorem chain (x y z : Prop) (h : consistent «giddul-b-benjamin» «rav» x y) (k : ¬(x ↔ z)) :
    ¬consistent «giddul-b-benjamin» «rav» z y := by
  rw [criterion] at *; grind

end Talmud.TestimonySymmetry
