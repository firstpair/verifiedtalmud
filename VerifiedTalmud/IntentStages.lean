import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 80b:9. Sheila and Ravina distinguish two different acts.
MODEL: independent intent flags. Use the unnamed comparison predicate
for Ravina since the bare name does not resolve his catalog identity.
-/
namespace Talmud.IntentStages
open Catalog

def accepted (v : Option Person) (impureIntent sprinkleIntent : Prop) :=
  (v = some «rabbi-sheila» ∧ ¬impureIntent) ∨ (v = none ∧ ¬sprinkleIntent)

theorem difference (i s : Prop) :
    ¬(accepted (some «rabbi-sheila») i s ↔ accepted none i s) ↔
      (i ∨ s) ∧ ¬(i ∧ s) := by
  simp [accepted]
  grind

theorem recover (i s j t : Prop) :
    ((accepted (some «rabbi-sheila») i s ↔ accepted (some «rabbi-sheila») j t) ∧
      (accepted none i s ↔ accepted none j t)) ↔ (i ↔ j) ∧ (s ↔ t) := by
  simp [accepted]
  grind

theorem noCombined :
    ¬∃ f : Prop → Prop, ∀ i s, f (i ∨ s) ↔ accepted (some «rabbi-sheila») i s := by
  rintro ⟨f,h⟩
  have yes := h False True
  have no := h True False
  simp [accepted] at yes no
  exact no yes

end Talmud.IntentStages
