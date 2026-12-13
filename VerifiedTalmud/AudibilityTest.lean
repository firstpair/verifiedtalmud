import VerifiedTalmud.Catalog

namespace Talmud.AudibilityTest
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 7:6:1.
MODELING: Model Abba Saul and Tarfon as separate additions to the same prior list. A positive voice flag means speech inside heard by neighbors. The curse flag includes the stated presence requirement. -/

def additional (p : Person) (base curse audible : Prop) :=
  base ∨ (p=«abba-shaul» ∧ curse) ∨ (p=«rabbi-tarfon» ∧ audible)

theorem gap (b c a : Prop) : (¬(additional «abba-shaul» b c a ↔ additional «rabbi-tarfon» b c a)) ↔ ¬b ∧ ¬(c ↔ a) := by
  have h : «abba-shaul» ≠ «rabbi-tarfon» := by decide
  unfold additional; grind

theorem both (b c a : Prop) : (additional «abba-shaul» b c a ∧ additional «rabbi-tarfon» b c a) ↔ b ∨ (c ∧ a) := by
  have h : «abba-shaul» ≠ «rabbi-tarfon» := by decide
  unfold additional; grind

end Talmud.AudibilityTest
