import VerifiedTalmud.Catalog
/-! 5:6:4. A switch changes legality from one stage to the next. Straw records the first stage and grain the second under the report attributed to Resh Lakish. Zeira questions precisely the direction that would release a later growth. -/
namespace Talmud.CanopySwitch
open Catalog

def report (p : Person) (first second straw grain : Bool) :=
  p = «rabbi-shimon-b-lakish» ∧ first ≠ second ∧ straw = first ∧ grain = second
def persistence (p : Person) (straw grain : Bool) :=
  p = «rav-zera» ∧ (straw = false → grain = false)
theorem reverse (a b s g : Bool) (h : report «rabbi-shimon-b-lakish» a b s g) : s = !g := by
  rcases h with ⟨_,ne,rfl,rfl⟩
  cases s <;> cases g <;> simp_all
theorem disputed (a b s g : Bool) (h : report «rabbi-shimon-b-lakish» a b s g) :
    ¬ persistence «rav-zera» s g ↔ (a = false ∧ b = true) := by
  rcases h with ⟨_,ne,rfl,rfl⟩
  cases s <;> cases g <;> simp_all [persistence]
theorem remaining (a b s g : Bool) (h : report «rabbi-shimon-b-lakish» a b s g) (p : persistence «rav-zera» s g) :
    s = true ∧ g = false := by
  have := reverse _ _ _ _ h
  unfold persistence at p; revert this; cases g <;> cases s <;> simp at * <;> grind

end Talmud.CanopySwitch
