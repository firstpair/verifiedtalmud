import VerifiedTalmud.Catalog

namespace Talmud.EntryImmersion
open Catalog

/- SOURCE: Yoma 30a:7–8.
MODELING: Two rationales for entry immersion. Compare what supports the requirement under Ben Zoma’s inference and Judah’s reminder. Do not infer that a person actually remembers an impurity. -/

def supports (p : Person) (entry : Prop) (analogy : Prop) (reminder : Prop) :=
 (p=«shimon-b-zoma» ∧ (entry ∧ analogy)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (entry ∧ reminder))

theorem contrast (entry : Prop) (analogy : Prop) (reminder : Prop) : supports «shimon-b-zoma» entry analogy reminder ∧ ¬supports «rabbi-yehudah-b-ilai» entry analogy reminder ↔ entry ∧ analogy ∧ ¬reminder := by
  have ne : «shimon-b-zoma» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold supports; grind

theorem intersection (entry : Prop) (analogy : Prop) (reminder : Prop) : ¬(supports «shimon-b-zoma» entry analogy reminder ↔ supports «rabbi-yehudah-b-ilai» entry analogy reminder) ↔ entry ∧ ¬(analogy ↔ reminder) := by
  have ne : «shimon-b-zoma» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold supports; grind

end Talmud.EntryImmersion
