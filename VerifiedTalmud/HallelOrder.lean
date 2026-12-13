import VerifiedTalmud.Catalog

namespace Talmud.HallelOrder
open Catalog

/- SOURCE: Jerusalem Berakhot 2:4:7–8. Jonah reports Nahman bar Adda on
Shema (another attribution is transmitted). The text independently extends
the order requirement. Abun orders five Hallel passages by the eras evoked.
MODELING: One distinct position per cited phrase in a recitation, in order
past, present generations, Messiah, Gog and Magog, future. Tests order alone. -/

def preserved (p : Nat → Nat) := ∀ i j : Nat, i < j → j < 5 → p i < p j

def shemaReading (reporter teacher : Person) (p : Nat → Nat) :=
  reporter = «rabbi-yonah» ∧ teacher = «rav-nahman-b-adda» ∧ preserved p

def sequence (speaker : Person) (p : Nat → Nat) :=
  speaker = «rabbi-abun-jerusalem» ∧ p 0 < p 1 ∧ p 1 < p 2 ∧
    p 2 < p 3 ∧ p 3 < p 4

theorem localSuffices (p : Nat → Nat) :
    sequence «rabbi-abun-jerusalem» p ↔
      shemaReading «rabbi-yonah» «rav-nahman-b-adda» p := by
  simp only [sequence, shemaReading, true_and, eq_self]
  constructor
  · intro h i j hij hj
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hi with rfl|rfl|rfl|rfl <;>
      rcases hj' with rfl|rfl|rfl|rfl <;> omega
  · intro h
    exact ⟨h 0 1 (by decide) (by decide), h 1 2 (by decide) (by decide),
      h 2 3 (by decide) (by decide), h 3 4 (by decide) (by decide)⟩

theorem tightSpan (p : Nat → Nat) (h : sequence «rabbi-abun-jerusalem» p) :
    p 0 + 4 ≤ p 4 ∧ (p 4 = p 0 + 4 ↔
      p 1 = p 0 + 1 ∧ p 2 = p 0 + 2 ∧ p 3 = p 0 + 3 ∧ p 4 = p 3 + 1) := by
  unfold sequence at h
  omega

theorem insertGap (p : Nat → Nat) (cut n : Nat) (h : sequence «rabbi-abun-jerusalem» p) :
    sequence «rabbi-abun-jerusalem» (fun i => if cut ≤ p i then p i + n else p i) := by
  unfold sequence at *
  grind

theorem interiorInversion (n : Nat) :
    ¬ sequence «rabbi-abun-jerusalem» (fun i => n + (if i = 1 then 2 else if i = 2 then 1 else i)) := by
  simp [sequence]

end Talmud.HallelOrder
