import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:7:3. Zeira uses marriage with children, Abbahu marriage alone.
MODEL: Compare the two definitions in this evidentiary context only.
-/
namespace Talmud.AdultDefinitions
open Catalog

def adult (v : Person) (married children : Prop) :=
  married ∧ (v=«rabbi-abahu» ∨ children)

theorem separating (m c : Prop) :
    (adult «rabbi-abahu» m c ∧ ¬ adult «rav-zera» m c) ↔ m ∧ ¬c := by
  simp [adult,«rabbi-abahu»,«rav-zera»] <;> grind

theorem cohort (m c : Nat → Prop) :
    (∀ i, adult «rabbi-abahu» (m i) (c i) ↔ adult «rav-zera» (m i) (c i)) ↔
      (∀ i, m i → c i) := by
  simp [adult,«rabbi-abahu»,«rav-zera»] <;> grind

end Talmud.AdultDefinitions
