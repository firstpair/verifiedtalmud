import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 115a:7. Rabbi Judah HaNasi raises two objections to Rabbi Yose son of Rabbi Yehuda’s clay account.
MODEL: Test availability and permission to destroy directly as independent conditions for this account only.
-/
namespace Talmud.JobObjections
open Catalog

def test (v : Person) (speaker : Person) (available permitted : Prop) := v=«rabi» ∧ speaker=«rabbi-yose-b-yehudah» ∧ available ∧ permitted

theorem single (a p : Prop) :
    (test «rabi» «rabbi-yose-b-yehudah» True p ∨ test «rabi» «rabbi-yose-b-yehudah» a True) ↔ a ∨ p := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem both (a p : Prop) :
    (¬test «rabi» «rabbi-yose-b-yehudah» a p ∧ (test «rabi» «rabbi-yose-b-yehudah» True p ∨ test «rabi» «rabbi-yose-b-yehudah» a True)) ↔ ¬(a ↔ p) := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.JobObjections
