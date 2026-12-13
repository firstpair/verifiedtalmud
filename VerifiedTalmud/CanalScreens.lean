import VerifiedTalmud.Catalog

namespace Talmud.CanalScreens
open Catalog
set_option autoImplicit false

/- Isolate the two-ended screen requirement. Alternatives in the discussion
   of openings and disputed narrow or shallow channels are not decided. -/
def compatible (speaker : Person) (depth width a b : Nat) :=
  speaker = «rabbi-yehudah-b-ilai» ∧
  (10 ≤ depth ∧ 4 ≤ width → 10 ≤ a ∧ 10 ≤ b)

theorem reply (d w a b : Nat) (missing : min a b < 10) :
    compatible «rabbi-yehudah-b-ilai» d w a b ↔ d < 10 ∨ w < 4 := by
  simp [compatible]
  omega

theorem ambiguity :
    compatible «rabbi-yehudah-b-ilai» 9 4 0 0 ∧
    compatible «rabbi-yehudah-b-ilai» 10 3 0 0 ∧
    ¬compatible «rabbi-yehudah-b-ilai» 10 4 20 0 := by
  simp [compatible]

theorem deficit (d w a b k : Nat) (hd : 10 ≤ d) (hw : 4 ≤ w) :
    compatible «rabbi-yehudah-b-ilai» d w (a+k) (b+k) ↔
    10 - min a b ≤ k := by
  simp [compatible,hd,hw]
  omega

end Talmud.CanalScreens
