import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 1:2:2. Rav and Samuel on ground conveyed with three trees.
MODEL: Two layouts, cluster or row. Read Samuel as including a row with the translation. Keep the upper spacing test symbolic and restrict to purchase.
-/
namespace Talmud.PurchasedTrees
open Catalog

def acquired (v : Person) (cluster upper : Prop) (gap ox : Nat) :=
  upper ∧ ox ≤ gap ∧ (cluster ∨ v = «shmuel-(amora)»)

theorem layouts (c u : Prop) (g o : Nat) :
    (acquired «shmuel-(amora)» c u g o ∧ ¬ acquired «rav» c u g o) ↔
    u ∧ o ≤ g ∧ ¬ c := by
  simp [acquired, «shmuel-(amora)», «rav»]
  grind

theorem noRoom (c : Prop) (g o : Nat) (h : g < o) :
    ¬ acquired «shmuel-(amora)» c True g o ∧ ¬ acquired «rav» c True g o := by
  unfold acquired
  grind

theorem oneWider (c u : Prop) (g o : Nat) :
    (¬ acquired «rav» c u g o ∧ acquired «rav» c u (g+1) o) ↔
    c ∧ u ∧ o = g+1 := by
  simp [acquired, «rav», «shmuel-(amora)»]
  grind

end Talmud.PurchasedTrees
