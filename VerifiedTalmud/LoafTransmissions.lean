import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 30a:18-20. The Gemara accepts two conflicting transmissions of Eliezer concerning a loaf forbidden to the speaker.
MODEL: Compare only the contrasted cases. Assume a personal eating oath is compatible with use and consecration bars use. Vary the intermediate formulation alone.
-/
namespace Talmud.LoafTransmissions
open Catalog

def usable (v : Person) (later object sacred : Prop) :=
  v=«rabbi-eliezer-b-hyrcanus» ∧ ¬sacred ∧ (object → later)

theorem difference (o s : Prop) :
    usable «rabbi-eliezer-b-hyrcanus» True o s ∧ ¬usable «rabbi-eliezer-b-hyrcanus» False o s ↔ o ∧ ¬s := by
  simp [usable] <;> grind

theorem both (o s : Prop) :
    (∀ r, ¬usable «rabbi-eliezer-b-hyrcanus» r o s) ↔ s := by
  constructor
  · intro h; simpa [usable] using h True
  · intro h r; simp [usable,h]

end Talmud.LoafTransmissions
