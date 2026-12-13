import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:1:1,3–4.
MODEL: Consider permission covering the actual layering of a vine.
None means no expiry. Temporary grants are half-open intervals.
-/

namespace Talmud.LayeredVines
open Catalog

def covers (start : Nat) (expiry : Option Nat) (t : Nat) : Prop :=
  start ≤ t ∧ ∀ e, expiry = some e → t < e

def eligible (reporter authority : Person) (s : Nat) (e : Option Nat) (t : Nat) : Prop :=
  authority = «rabbi-ammi» ∧ covers s e t ∧
    (reporter = «rabbi-yonah» ∨ (reporter = «rabbi-yose-b-zevida» ∧ e = none))

theorem separatingGrant (s t : Nat) (e : Option Nat) :
    (eligible «rabbi-yonah» «rabbi-ammi» s e t ∧
    ¬ eligible «rabbi-yose-b-zevida» «rabbi-ammi» s e t) ↔
    ∃ n, e = some n ∧ s ≤ t ∧ t < n := by
  cases e <;> simp [eligible,covers,«rabbi-yonah»,«rabbi-yose-b-zevida»]

theorem positiveTerm (s n : Nat) :
    (∃ t, eligible «rabbi-yonah» «rabbi-ammi» s (some n) t) ↔ s < n := by
  simp [eligible,covers]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · exact fun h => ⟨s,Nat.le_refl _,h⟩

theorem noFiniteSubstitute (s t : Nat) (h : s ≤ t) :
    (∀ n, ¬ eligible «rabbi-yose-b-zevida» «rabbi-ammi» s (some n) t) ∧
    eligible «rabbi-yose-b-zevida» «rabbi-ammi» s none t := by
  simp [eligible,covers,h,«rabbi-yonah»,«rabbi-yose-b-zevida»]

def unauthorized (teacher : Person) (s : Nat) (e : Option Nat) (t : Nat) : Prop :=
  teacher = «rabbi-yochanan-b-napacha» ∧ ¬ covers s e t

theorem motive (s t : Nat) (e : Option Nat) :
    eligible «rabbi-yonah» «rabbi-ammi» s e t ↔
    ¬ unauthorized «rabbi-yochanan-b-napacha» s e t := by
  simp [eligible,unauthorized]

theorem distinctGrounds (s : Nat) :
    ¬ unauthorized «rabbi-yochanan-b-napacha» s (some (s+1)) s ∧
    ¬ eligible «rabbi-yose-b-zevida» «rabbi-ammi» s (some (s+1)) s := by
  simp [eligible,unauthorized,covers,«rabbi-yonah»,«rabbi-yose-b-zevida»]

end Talmud.LayeredVines
