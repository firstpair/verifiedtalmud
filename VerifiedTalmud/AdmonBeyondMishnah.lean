import VerifiedTalmud.Catalog

namespace Talmud.AdmonBeyondMishnah
open Catalog

/- SOURCE: Ketubot 109a:5.
MODELING: Use Nahman's answer to Rava on Gamliel's express endorsement of Admon. Treat the two collections as distinct for testing a restricted reading. -/

def general (p : Person) (supports : Prop) (follow : Prop) := p=«rav-nachman-b-yaakov» ∧ (supports → follow)

def limited (supports : Prop) (mishnah : Prop) (follow : Prop) := supports ∧ mishnah → follow

theorem whatTheRestrictionLoses (supports : Prop) (mishnah : Prop) (follow : Prop) : limited supports mishnah follow ∧ ¬general «rav-nachman-b-yaakov» supports follow ↔ supports ∧ ¬mishnah ∧ ¬follow := by
  unfold general limited at *
  grind

theorem sourceExclusionUnnecessary (supports : Prop) (mishnah : Prop) (baraita : Prop) (follow : Prop) : general «rav-nachman-b-yaakov» supports follow → supports → baraita → ¬mishnah → follow ∧ limited supports mishnah False := by
  unfold general limited at *
  grind

end Talmud.AdmonBeyondMishnah
