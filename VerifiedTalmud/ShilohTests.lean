import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:12:3. Yose ben Ilay reconciles dwelling and house. Zeira supplies a minimum. In 1:12:5 Simeon bar Miasha asks about the visible site.
MODEL: Keep construction and visibility separate.
-/
namespace Talmud.ShilohTests
open Catalog

def structureFits (report : Person) (stone curtains : Prop) :=
  report = «rebbi-yose-b-rebbi-ilay» ∧ stone ∧ curtains

def visible (asker : Person) (strict : Bool) (town tent : Prop) :=
  asker = «rebbi-simeon-b-miasha» ∧ town ∧ (strict = true → tent)

theorem additional (s c : Prop) (n : Nat) :
    (structureFits «rebbi-yose-b-rebbi-ilay» s c ∧
      ¬ (structureFits «rebbi-yose-b-rebbi-ilay» s c ∧ 10 ≤ n)) ↔
      s ∧ c ∧ n < 10 := by
  simp [structureFits]; grind

theorem lineOfSight (t s : Prop) :
    (visible «rebbi-simeon-b-miasha» false t s ∧
      ¬ visible «rebbi-simeon-b-miasha» true t s) ↔ t ∧ ¬ s := by
  simp [visible]; grind

theorem implication (s : Prop) :
    (∀ t, visible «rebbi-simeon-b-miasha» false t s →
      visible «rebbi-simeon-b-miasha» true t s) ↔ s := by
  simp [visible]
  exact ⟨fun h => (h True trivial).2, fun h _ q => ⟨q,h⟩⟩

end Talmud.ShilohTests
