import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:3:5. Yohanan requires an oath. Hiyya bar Yosef's court qualification is restricted to a preemptive oath.
MODEL: Compare necessary tests on the theft plea, excluding any earlier sworn loss plea.
-/
namespace Talmud.OathVenue
open Catalog

def passes (v : Person) (sworn owed court : Prop) :=
  sworn ∧ (v = «rav-hiyya-b-yosef» → owed ∨ court)

theorem stricter (s o c : Prop) :
    (passes «rabbi-yochanan-b-napacha» s o c ∧ ¬ passes «rav-hiyya-b-yosef» s o c) ↔
      s ∧ ¬ o ∧ ¬ c := by
  simp [passes, «rabbi-yochanan-b-napacha», «rav-hiyya-b-yosef»]
  grind

theorem venueMatters (s o : Prop) :
    (passes «rav-hiyya-b-yosef» s o True ↔ passes «rav-hiyya-b-yosef» s o False) ↔
      (s → o) := by
  simp [passes]

theorem outside (o : Prop) : passes «rav-hiyya-b-yosef» True o False ↔ o := by
  simp [passes]

end Talmud.OathVenue
