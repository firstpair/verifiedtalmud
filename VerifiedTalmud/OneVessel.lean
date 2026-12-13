import VerifiedTalmud.Catalog
/-! Shabbat 120a:2–5. MODEL: isolate the quantity restriction.
Rav's courtyard distinction applies to collected loads only. The
cloak question tests whether assembly of the load or carrying it
together is decisive. The vessel comparison concerns the wording
of the restriction on a second vessel in 117b:3. -/
namespace Talmud.OneVessel
open Catalog

def permits (p : Person) (single same : Bool) (n : Nat) :=
  (p = «rav-huna» ∧ (single ∨ n ≤ 3)) ∨
  (p = «rav» ∧ single = false ∧ (same ∨ n ≤ 3))

theorem collecting (same : Bool) (n : Nat) :
    (permits «rav-huna» false same n ↔ n ≤ 3) ∧
    (permits «rav» false same n ↔ same ∨ n ≤ 3) := by
  simp [permits,show «rav-huna» ≠ «rav» by decide,show «rav» ≠ «rav-huna» by decide]

theorem test (same : Bool) (n : Nat) :
    (permits «rav» false same n ∧ ¬ permits «rav-huna» false same n) ↔
    same = true ∧ 3 < n := by
  rw [(collecting same n).1,(collecting same n).2]; cases same <;> simp

theorem hundred (same : Bool) :
    permits «rav-huna» true same 100 ∧ (permits «rav» false same 100 ↔ same = true) := by
  rw [(collecting same 100).2]
  exact ⟨.inl ⟨rfl,.inl rfl⟩,by simp⟩

def cloak (asker : Person) (oneLoad : Bool) (n : Nat) :=
  asker = «rav-huna-b-r-yehoshua» ∧ permits «rav-huna» oneLoad false n

theorem dilemma (n : Nat) :
    (cloak «rav-huna-b-r-yehoshua» true n ∧ ¬ cloak «rav-huna-b-r-yehoshua» false n) ↔
      3 < n := by
  simp [cloak,permits,show «rav-huna» ≠ «rav» by decide]

def sizeRule (source speaker : Person) (vessels capacity : Nat) :=
  source = «rav-sheizvi» ∧ speaker = «rav-chisda» ∧ vessels = 1 ∧ capacity ≤ 3
def vesselRule (p : Person) (vessels : Nat) := p = «rava» ∧ vessels = 1

theorem correction (v c : Nat) :
    (vesselRule «rava» v ∧ ¬ sizeRule «rav-sheizvi» «rav-chisda» v c) ↔
    v = 1 ∧ 3 < c := by simp [vesselRule,sizeRule]; omega

theorem matching (k : Bool) :
    (∀ c, cloak «rav-huna-b-r-yehoshua» k c ↔ vesselRule «rava» 1) ↔ k = true := by
  constructor
  · intro h
    have t := (h 4).mpr ⟨rfl,rfl⟩
    simpa [cloak,permits,show «rav-huna» ≠ «rav» by decide] using t
  · rintro rfl c; simp [cloak,permits,vesselRule]

theorem cannot_reduce_to_capacity :
    ¬ ∃ f : Nat → Prop, ∀ a b, 0 < a → 0 < b →
       (f (a+b) ↔ vesselRule «rava» 1) ∧ (f (a+b) ↔ vesselRule «rava» 2) := by
  rintro ⟨_,h⟩
  have t := h 1 1 (by decide) (by decide)
  simp [vesselRule] at t

theorem split_load (n : Nat) :
    (∃ a b, 0 < a ∧ 0 < b ∧ a+b = n ∧ a ≤ 3 ∧ b ≤ 3 ∧
     ¬ sizeRule «rav-sheizvi» «rav-chisda» 1 n) ↔ 4 ≤ n ∧ n ≤ 6 := by
  simp only [sizeRule,true_and]
  constructor
  · rintro ⟨_,_,h⟩; omega
  · intro h; exact ⟨3,n-3,by omega⟩
end Talmud.OneVessel
