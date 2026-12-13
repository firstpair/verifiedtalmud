import VerifiedTalmud.Catalog

namespace Talmud.StoredAmount
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 7:3:1–2.
MODELING: Separate the quantity and benefit readings by the textual support assigned to each. Allow both readings as witnesses without requiring that one manuscript contains both. -/

def supported (p : Person) (offering anyAmount : Prop) :=
 (p=«rav-chisda» ∧ offering) ∨ ((p=«rabbi-elazar-b-pedat» ∨ p=«rabbi-yochanan-b-napacha») ∧ anyAmount)

theorem gap (a b : Prop) : supported «rav-chisda» a b ∧ ¬supported «rabbi-elazar-b-pedat» a b ↔ a ∧ ¬b := by
  have h : «rav-chisda» ≠ «rabbi-elazar-b-pedat» := by decide
  have k : «rav-chisda» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold supported; grind

theorem same (a b : Prop) : supported «rabbi-elazar-b-pedat» a b ↔ supported «rabbi-yochanan-b-napacha» a b := by
  have h : «rav-chisda» ≠ «rabbi-elazar-b-pedat» := by decide
  have k : «rav-chisda» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold supported; grind

end Talmud.StoredAmount
