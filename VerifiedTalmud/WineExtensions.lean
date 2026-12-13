import VerifiedTalmud.Catalog

namespace Talmud.WineExtensions
open Catalog

/- SOURCE: Berakhot 42b:2–3.
MODELING: Compare the stated settings for wine before a meal exempting later wine. Treat the additional occasions as sufficient within Joshua ben Levi’s report. -/

def qualifies (p : Person) festival bath (bleeding : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (festival)) ∨ (p=«rabbi-yehoshua-b-levi» ∧ (festival ∨ bath ∨ bleeding))

theorem contrast festival bath (bleeding : Prop) : qualifies «rabbi-yehoshua-b-levi» festival bath bleeding ∧ ¬qualifies «rabbi-yochanan-b-napacha» festival bath bleeding ↔ ¬festival ∧ (bath ∨ bleeding) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold qualifies; grind

theorem intersection festival bath (bleeding : Prop) : ¬qualifies «rabbi-yochanan-b-napacha» festival bath bleeding ∧ ¬qualifies «rabbi-yehoshua-b-levi» festival bath bleeding ↔ ¬festival ∧ ¬bath ∧ ¬bleeding := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold qualifies; grind

end Talmud.WineExtensions
