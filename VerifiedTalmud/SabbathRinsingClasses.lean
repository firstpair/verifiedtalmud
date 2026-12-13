import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 22:2:1. Prior hot preparation permits soaking. Without it a rinse that completes preparation is excluded.
MODEL: Partition into previously heated, ordinary unheated and the listed finishing exceptions. Count items admitting at least one listed operation.
-/
namespace Talmud.SabbathRinsingClasses
open Catalog

def usable (heated ordinary exceptions total allowed : Nat) := total=heated+ordinary+exceptions ∧ allowed=heated+ordinary

theorem criterion (h o e t a : Nat) (hyp : usable h o e t a) :
    t-a=e ∧ (a=t ↔ e=0) := by
  simp [usable] at * <;> grind

theorem boundary (h o e t a : Nat) (k : Nat) (k' : usable h o e t a) (l : k≤o) :
    usable (h+k) (o-k) e t a := by
  simp [usable] at * <;> grind

end Talmud.SabbathRinsingClasses
