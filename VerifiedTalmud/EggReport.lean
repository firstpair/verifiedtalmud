import VerifiedTalmud.Catalog
/-! 5:1:4. Separate bracing an egg from covering it. Use Mana’s noncontact proviso for Shmuel’s permission. Shimon explicitly denies hearing this directly from his father. His sister remains unnamed. -/
namespace Talmud.EggReport
open Catalog

def cover (p : Person) (contact : Prop) := p = «shmuel-(amora)» ∧ ¬contact
def report (p : Person) (viaSister : Prop) (origin : Person) :=
  p = «rebbi-simeon-b-rebbi-yannai» ∧ viaSister ∧ origin = «rabbi-yannai»
theorem boundary (c : Prop) : (cover «shmuel-(amora)» c ↔ cover «rabbi-yannai» c) ↔ c := by
  classical
  simp [cover,show «rabbi-yannai» ≠ «shmuel-(amora)» by decide]
theorem recover (f : Person) (s : Prop) (r : report «rebbi-simeon-b-rebbi-yannai» s f) (c : Prop) :
    s ∧ ¬cover f c := by
  exact ⟨r.2.1,fun h => (show «rabbi-yannai» ≠ «shmuel-(amora)» by decide) (r.2.2.symm.trans h.1)⟩
theorem possible (c : Prop) (h : cover «shmuel-(amora)» c) (f : Person) (r : report «rebbi-simeon-b-rebbi-yannai» True f) :
    ¬c ∧ ¬cover f c := ⟨h.2,(recover _ _ r c).2⟩

end Talmud.EggReport
