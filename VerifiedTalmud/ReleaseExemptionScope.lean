import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Makkot 2:1:2. The Yerushalmi gives Rabbi Yehuda’s and Rabbi Shimon’s exemptions different settings.
MODEL: In a two-case comparison b selects rope breakage rather than trowel slippage. Track only the explicit exemption for less than total release of rope or implement, not positive liability.
-/
namespace Talmud.ReleaseExemptionScope
open Catalog

def test (v : Person) (b r t : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ¬b ∧ ¬r ∨ v=«shimon-bar-yochai» ∧ b ∧ ¬t

theorem criterion (b r t : Prop) :
    (test «rabbi-yehudah-b-ilai» b r t ∨ test «shimon-bar-yochai» b r t) ∧ (test «rabbi-yehudah-b-ilai» (¬b) r t ∨ test «shimon-bar-yochai» (¬b) r t) ↔ ¬r ∧ ¬t := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (b r t : Prop) (h : test «rabbi-yehudah-b-ilai» b r t ∨ test «shimon-bar-yochai» b r t) :
    ¬test «rabbi-yehudah-b-ilai» (¬b) r t ∧ ¬test «shimon-bar-yochai» (¬b) r t ↔ r ∨ t := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.ReleaseExemptionScope
