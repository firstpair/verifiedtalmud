import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 19b:1. Judah describes motive where the first formulation describes sight lines.
MODEL: Compare the criteria, without deciding whether Judah explains or disputes the baraita. Assume two exclusive motives.
-/
namespace Talmud.ConsolerExemption
open Catalog

def exempt (v : Option Person) (sees motive : Prop) :=
  if v=some «rabbi-yehudah-b-ilai» then motive else sees

theorem diverge (s m : Prop) :
    ¬(exempt none s m ↔ exempt (some «rabbi-yehudah-b-ilai») s m) ↔ (s ∧ ¬m) ∨ (m ∧ ¬s) := by
  simp [exempt]; grind

theorem coincide (s m : Nat → Prop) :
    (∀ i, exempt none (s i) (m i) ↔ exempt (some «rabbi-yehudah-b-ilai») (s i) (m i)) ↔ s=m := by
  simp [exempt]; exact ⟨fun h => funext fun i => propext (h i), by intro h; simp [h]⟩

end Talmud.ConsolerExemption
