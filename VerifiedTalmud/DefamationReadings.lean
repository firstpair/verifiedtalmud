import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 46a:25. Isaac bar Rav Jacob bar Giyyorei transmits Yohanan. The supplied English reads an inclusive qualification where the Hebrew states the atypical case.
MODEL: Compare necessary conditions alone, before the challenge at 46a:26.
-/
namespace Talmud.DefamationReadings
open Catalog

def passes (report : Person) (inclusive : Bool) (ordinary exceptional charge : Prop) :=
  report = «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» ∧ charge ∧
    (exceptional ∨ (inclusive ∧ ordinary))

theorem variant (a b c : Prop) :
    (passes «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» true a b c ∧
     ¬ passes «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» false a b c) ↔ c ∧ a ∧ ¬ b := by
  simp [passes]; grind

theorem objection (c : Prop) :
    (∀ i, ¬ passes «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» i False False c) ∧
    (∀ a b i, passes «rabbi-yitzhak-b-rav-yaakov-b-giyyorei» i a b c → c) := by
  simp [passes]; grind

end Talmud.DefamationReadings
