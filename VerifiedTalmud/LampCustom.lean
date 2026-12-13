import VerifiedTalmud.Catalog

namespace Talmud.LampCustom
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:4:1–3.
MODELING: Household lamps on the Day of Atonement. Restrict to the stated Sabbath override and normal local custom, excluding public buildings. Compare verdicts without inferring an unconditional command. -/

def light (p : Person) (sabbath custom : Prop) :=
  p = «rabbi-shimon-b-elazar» ∧ (sabbath ∨ custom)

theorem override (s c : Prop) :
    (light «rabbi-shimon-b-elazar» s c ∧ ¬ c) ↔ s ∧ ¬ c := by
  simp [light]
  <;> grind

theorem hidesCustom (s : Prop) :
    (∀ c : Prop, light «rabbi-shimon-b-elazar» s c) ↔ s := by
  constructor
  · intro h
    exact (h False).2.resolve_right id
  · exact fun h _ => ⟨rfl,Or.inl h⟩

theorem identify (s c : Prop) :
    (light «rabbi-shimon-b-elazar» s c ↔ light «rabbi-shimon-b-elazar» s (¬ c)) ↔ s := by
  simp [light]
  <;> grind

end Talmud.LampCustom
