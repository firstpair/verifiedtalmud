import VerifiedTalmud.Catalog

namespace Talmud.ReservedWine
open Catalog

/- SOURCE: Jerusalem Talmud Demai 7:4:1–2.
MODELING: The declaration specifies two, ten and nine log. Assume distinct reserved amounts and homogeneous integral units. Keeping enough wine is a necessary feasibility condition, not an answer to the objections. Track the two reported concerns separately without resolving the meaning of יסייע. -/

def possible (stock consumed lost : Nat) :=
  2+10+9 ≤ stock-consumed-lost
def objects (p : Person) (first forget : Prop) :=
  (p=«rabbi-yose-b-chalafta» ∧ first) ∨ (p=«shimon-bar-yochai» ∧ forget)

theorem reserve (s c l : Nat) :
    possible s c l ↔ c+l+21≤s := by
  unfold possible
  omega

theorem robust (s c cap : Nat) :
    (∀ l, l≤cap → possible s c l) ↔ c+cap+21≤s := by
  constructor
  · intro h
    exact (reserve s c cap).mp (h cap (by omega))
  · intro h l b
    rw [reserve]
    omega

theorem sharedObjection (a b : Prop) :
    (objects «rabbi-yose-b-chalafta» a b ∧ objects «shimon-bar-yochai» a b) ↔ a ∧ b := by
  have h : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold objects
  grind

end Talmud.ReservedWine
