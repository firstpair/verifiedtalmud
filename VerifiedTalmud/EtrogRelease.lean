import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 46b:11. Rav permits eating each designated etrog after use. Rav Asi delays until the next day.
MODEL: Compare the seven-fruit schedule after the day’s use. Leave the numbered identity of Asi unresolved. The later diaspora question is separate.
-/
namespace Talmud.EtrogRelease
open Catalog

def released (v : Option Person) (day : Nat) :=
  min 7 (if v=some «rav» then day else day-1)

theorem gap (d : Nat) :
    released (some «rav») d-released none d=1 ↔ 1≤d ∧ d≤7 := by
  simp [released]; omega

theorem lag (d : Nat) :
    released (some «rav») d=released none (d+1) ∧ (released (some «rav») d=7 ↔ 7≤d) := by
  simp [released] <;> omega

end Talmud.EtrogRelease
