import VerifiedTalmud.Catalog

namespace Talmud.PrayerCount
open Catalog
set_option autoImplicit false

/-! Levi's three extensions of the earlier correspondences.
The counts are inputs from the passage. -/
inductive Scheme where | psalm | shema | spine
inductive Addition where | glory | one | small

def author : Scheme → Person
  | .psalm => «rabbi-hillel-b-rabbi-shmuel-b-nahmani»
  | .shema => «rav-yosef-b-chiyya»
  | .spine => «rabbi-yehoshua-b-levi»

def extra : Scheme → Addition
  | .psalm => .glory
  | .shema => .one
  | .spine => .small

def covered (s : Scheme) (counted : Addition → Prop) (n : Nat) :=
  (n = 18 ∧ ¬counted (extra s)) ∨ (n = 19 ∧ counted (extra s))

theorem uniquely_needed (s : Scheme) (c : Addition → Prop) :
    covered s c 19 ↔ c (extra s) := by
  simp [covered]

theorem clues (s : Scheme) :
    (covered s (fun x => x = .glory) 19 ↔ author s = «rabbi-hillel-b-rabbi-shmuel-b-nahmani») ∧
    (covered s (fun x => x = .one) 19 ↔ author s = «rav-yosef-b-chiyya») ∧
    (covered s (fun x => x = .small) 19 ↔ author s = «rabbi-yehoshua-b-levi») := by
  cases s <;> simp [covered,extra,author] <;> decide

theorem count_not_enough :
    ¬∃ f : Nat → Person, ∀ s c n, covered s c n → f n = author s := by
  rintro ⟨f,h⟩
  have k := h .psalm (fun _ => True) 19 (Or.inr ⟨rfl,trivial⟩)
  have j := h .shema (fun _ => True) 19 (Or.inr ⟨rfl,trivial⟩)
  exact (by decide : author .psalm ≠ author .shema) (k.symm.trans j)

theorem all_extensions (c : Addition → Prop) :
    (∀ s, covered s c 19) ↔ ∀ a, c a := by
  simp only [uniquely_needed]
  constructor
  · intro h a
    cases a
    · exact h .psalm
    · exact h .shema
    · exact h .spine
  · exact fun h s => h _

theorem unmodified (c : Addition → Prop) (s : Scheme) :
    ¬(covered s c 18 ∧ covered s c 19) := by
  simp [covered]

end Talmud.PrayerCount
