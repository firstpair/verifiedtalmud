import VerifiedTalmud.Catalog

namespace Talmud.WarningSources
open Catalog

/- SOURCE: Makkot 14b:6–12.
MODELING: Compare sources for the warning on sacred food. Distinguish Lakish’s reading of the contact verse from Yohanan’s transmitted verbal analogy. These are proof routes only. -/

def derives (p : Person) (verse : Prop) (analogy : Prop) :=
 (p=«rabbi-shimon-b-lakish» ∧ (verse)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (analogy))

theorem contrast (verse : Prop) (analogy : Prop) : ¬analogy → (derives «rabbi-shimon-b-lakish» verse analogy ∧ ¬derives «rabbi-yochanan-b-napacha» verse analogy ↔ verse) := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold derives; grind

theorem intersection (verse : Prop) (analogy : Prop) : ¬derives «rabbi-shimon-b-lakish» verse analogy ∧ ¬derives «rabbi-yochanan-b-napacha» verse analogy ↔ ¬(verse ∨ analogy) := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold derives; grind

end Talmud.WarningSources
