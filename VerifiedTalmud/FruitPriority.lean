import VerifiedTalmud.Catalog

namespace Talmud.FruitPriority
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:4:1–2.
MODELING: Count choices among available kinds, separating members of the seven from the rest. On Joshua ben Levi’s account of the Sages, intending bread opens free choice. In the absence of a priority kind both tests leave the available choices unrestricted. -/

def choices (p : Person) (bread : Bool) (seven other : Nat) :=
  if seven = 0 ∨ (bread = true ∧ p = «rabbi-yehoshua-b-levi») then seven + other else seven

theorem exactGain (b : Bool) (s o : Nat) :
    choices «rabbi-yehoshua-b-levi» b s o - choices «rabbi-yehudah-b-ilai» b s o =
      if 0 < s ∧ b = true then o else 0 := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-yehoshua-b-levi» := by decide
  cases b <;> cases s <;> simp [choices,h]

theorem disagreement (b : Bool) (s o : Nat) :
    choices «rabbi-yehudah-b-ilai» b s o < choices «rabbi-yehoshua-b-levi» b s o
    ↔ 0 < s ∧ 0 < o ∧ b = true := by
  have := exactGain b s o
  split at this <;> grind

theorem firstPriority (s o : Nat) :
    choices «rabbi-yehudah-b-ilai» false (s+1) o <
      choices «rabbi-yehudah-b-ilai» false s o ↔ s = 0 ∧ 1 < o := by
  simp [choices]
  <;> split <;> omega

end Talmud.FruitPriority
