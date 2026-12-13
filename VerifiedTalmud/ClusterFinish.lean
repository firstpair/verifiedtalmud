import VerifiedTalmud.Catalog

namespace Talmud.ClusterFinish
open Catalog
set_option autoImplicit false

def finish (speaker : Person) (lawfulStart resumed : Prop) :=
  lawfulStart ∧ (speaker = «rabbi-eliezer-b-hyrcanus» ∨ resumed)

theorem pending (s r : Prop) :
    finish «rabbi-eliezer-b-hyrcanus» s r ∧ ¬finish «rabbi-natan-habavli» s r ↔ s ∧ ¬r := by
  simp [finish,show «rabbi-natan-habavli» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  grind

theorem later (s r : Prop) :
    (finish «rabbi-eliezer-b-hyrcanus» s r ↔ finish «rabbi-natan-habavli» s r) ↔ (s → r) := by
  simp [finish,show «rabbi-natan-habavli» ≠ «rabbi-eliezer-b-hyrcanus» by decide]

end Talmud.ClusterFinish
