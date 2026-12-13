import VerifiedTalmud.Catalog

namespace Talmud.CourtDelay
open Catalog
set_option autoImplicit false

/-! The claim is assumed clear. Model only whether delay is required,
using loss before a hearing as the definition of urgency. -/
def mayAct (judge : Person) (hearing loss : Nat) :=
  judge = «rav-nachman-b-yaakov» ∨
    judge = «rav-yehudah-b-yechezkel» ∧ loss < hearing

theorem divide (h l : Nat) :
    (mayAct «rav-nachman-b-yaakov» h l ∧ ¬ mayAct «rav-yehudah-b-yechezkel» h l)
      ↔ h ≤ l := by
  simp [mayAct,show «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» by decide]

theorem change_by_delay (h l d : Nat) :
    (¬mayAct «rav-yehudah-b-yechezkel» h l ∧
      mayAct «rav-yehudah-b-yechezkel» (h+d) l) ↔ h ≤ l ∧ l-h < d := by
  simp [mayAct,show «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» by decide]
  omega

theorem robust_permission (h earliest latest : Nat) (k : earliest ≤ latest) :
    (∀ l, earliest ≤ l → l ≤ latest → mayAct «rav-yehudah-b-yechezkel» h l) ↔
    latest < h := by
  simp [mayAct,show «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» by decide]
  constructor
  · intro hh
    exact hh latest k (by omega)
  · intros
    omega

end Talmud.CourtDelay
