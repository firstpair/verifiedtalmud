import VerifiedTalmud.Catalog

namespace Talmud.EstateContinuation
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:3:2–3.
MODELING: Use fixed positive combined monthly maintenance and whole coins. Rav’s twelve-month opening test is one view. Apply Yohanan’s continuation answer to the case that lawfully started under it, without assigning him the general choice of threshold. -/

def large (p : Person) (monthly value : Nat) :=
  p = rav ∧ 12*monthly ≤ value
def continuing (p : Person) (started : Prop) (current : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ started ∧ 0 < current

theorem gap (m start current : Nat) :
    (continuing «rabbi-yochanan-b-napacha» (large rav m start) current ∧
      ¬large rav m current) ↔ 12*m ≤ start ∧ 0 < current ∧ current < 12*m := by
  simp [large,continuing]
  <;> omega

theorem drop (m start lost : Nat) (h : large rav m start) :
    (continuing «rabbi-yochanan-b-napacha» (large rav m start) (start-lost) ∧
      ¬large rav m (start-lost)) ↔ start-12*m < lost ∧ lost < start := by
  simp [large,continuing] at *
  <;> omega

theorem history (m : Nat) (pos : 0 < m) :
    ¬∃ f : Nat → Prop, ∀ start current, current ≤ start →
      (f current ↔ continuing «rabbi-yochanan-b-napacha» (large rav m start) current) := by
  rintro ⟨f,h⟩
  have a := h 1 1 (by omega)
  have b := h (12*m) 1 (by omega)
  simp [large,continuing] at a b
  grind

end Talmud.EstateContinuation
