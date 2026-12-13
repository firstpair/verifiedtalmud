import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 29a:8-11. Resh Lakish infers that the table is moved. The Gemara contrasts the metal lamp whose susceptibility was already clear.
MODEL: Within the two vessel classes use exclusion of stationary wood as the only material obstacle. Compare what susceptibility entails about movement.
-/
namespace Talmud.TableAndLampSusceptibility
open Catalog

def test (v : Person) (metal moved : Prop) := v=«rabbi-shimon-b-lakish» ∧ (metal ∨ moved)

theorem criterion (m : Prop) :
    (∀ p : Prop, test «rabbi-shimon-b-lakish» m p → p) ↔ ¬m := by
  constructor
  · intro h m'
    exact h False (by simp [test,m'])
  · intro h p k
    simpa [test,h] using k

theorem boundary (m : Prop) :
    (test «rabbi-shimon-b-lakish» m True ↔ test «rabbi-shimon-b-lakish» m False) ↔ m := by
  simp [test] at * <;> grind

end Talmud.TableAndLampSusceptibility
