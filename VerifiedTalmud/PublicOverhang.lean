import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 2:11:1. Judah specifies loads, Simeon the plumb line. Johanan's ruling is reported in 2:11:5.
MODEL: a residual branch has a lowest height. No ordering of load heights is assumed.
-/
namespace Talmud.PublicOverhang
open Catalog

def clears (v : Person) (branch : Prop) (height flax vines : Nat) :=
  (v = «rabbi-yehudah-b-ilai» ∧ (branch → flax ≤ height ∧ vines ≤ height)) ∨
  (v = «shimon-bar-yochai» ∧ ¬branch)

theorem gap (b : Prop) (h f g : Nat) :
    (clears «rabbi-yehudah-b-ilai» b h f g ∧
      ¬ clears «shimon-bar-yochai» b h f g) ↔ b ∧ max f g ≤ h := by
  simp [clears,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»]
  grind

def practice (v : Person) (b : Prop) (h f g : Nat) :=
  v = «rabbi-yochanan-b-napacha» ∧ clears «shimon-bar-yochai» b h f g

theorem noThreshold (f g : Nat) :
    ¬ ∃ n : Nat, ∀ h, practice «rabbi-yochanan-b-napacha» True h f g ↔ n ≤ h := by
  rintro ⟨n,r⟩
  have := (r n).mpr (Nat.le_refl _)
  simp [practice,clears,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at this

end Talmud.PublicOverhang
