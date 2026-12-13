import VerifiedTalmud.Catalog

namespace Talmud.BakerMarkets
open Catalog

/- SOURCE: Avodah Zarah 35b:16–19.
MODELING: Compare two necessary filters on the supposed baker leniency. The narrative denies that Rabbi actually licensed the bread. -/

def qualifies (p : Person) localJewish (field : Prop) :=
 (p=«rabbi-helbo» ∧ (¬localJewish)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (field))

theorem contrast localJewish (field : Prop) : qualifies «rabbi-helbo» localJewish field ∧ ¬qualifies «rabbi-yochanan-b-napacha» localJewish field ↔ ¬localJewish ∧ ¬field := by
  have ne : «rabbi-helbo» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold qualifies; grind

theorem intersection localJewish (field : Prop) : qualifies «rabbi-yochanan-b-napacha» localJewish field ∧ ¬qualifies «rabbi-helbo» localJewish field ↔ field ∧ localJewish := by
  have ne : «rabbi-helbo» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold qualifies; grind

end Talmud.BakerMarkets
