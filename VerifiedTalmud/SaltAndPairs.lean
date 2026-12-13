import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 89b:8-9. Rava replaces Abaye’s geographical distinction with count, stipulation and salting.
MODEL: Only single fruits and pairs in the stated worker case. Ordinary permission is held fixed. No general ruling about other kinds of consumption.
-/
namespace Talmud.SaltAndPairs
open Catalog

def allowed (v : Person) (pair stipulated salt : Prop) :=
  v=«rava» ∧ (pair → ¬stipulated ∧ ¬salt)

theorem saltEffect (p s : Prop) :
    allowed «rava» p s False ∧ ¬allowed «rava» p s True ↔ p ∧ ¬s := by
  simp [allowed] <;> grind

theorem indistinguishable (s t : Prop) :
    (∀ p, allowed «rava» p s False ↔ allowed «rava» p False t) ↔ (s↔t) := by
  constructor
  · intro h; have a:=h True; simp [allowed] at a; grind
  · intro h p; simp [allowed,h]

end Talmud.SaltAndPairs
