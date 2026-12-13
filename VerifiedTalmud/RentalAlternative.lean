import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:13:2. Nahman bar Jacob and Abime bar Pappai answer the no-house question. The passage then gives a house-or-money case.
MODEL: Represent alternative forms of fulfillment separately. Do not identify rental with payment of a ketubah.
-/
namespace Talmud.RentalAlternative
open Catalog

def answers (v : Person) (rented : Prop) :=
  (v = «abime-b-pappai» ∨ v = «rav-nachman-b-yaakov») ∧ rented

def covered (v : Person) (period first renewal : Nat) :=
  answers v (∀ day, day < period → day < first ∨ (first ≤ day ∧ day < first+renewal))

theorem noConveyance (period first : Nat) :
    ¬ ∀ renewal : Nat, ∀ conveyed : Prop,
      (covered «abime-b-pappai» period first renewal ∧
       covered «rav-nachman-b-yaakov» period first renewal) → conveyed := by
  intro h
  apply h period False
  exact ⟨⟨Or.inl rfl, by intro day hd; omega⟩, ⟨Or.inr rfl, by intro day hd; omega⟩⟩

theorem leastRenewal (period first renewal : Nat) :
    covered «abime-b-pappai» period first renewal ↔ period - first ≤ renewal := by
  constructor
  · intro h
    by_cases a : period ≤ first+renewal
    · omega
    have k := h.2 (first+renewal) (by omega)
    omega
  · intro h
    exact ⟨Or.inl rfl, by intro day hd; omega⟩

def settlement (house : Prop) (cash : Nat) := house ∨ 20 ≤ cash

theorem necessity (cash : Nat) :
    (∀ h, settlement h cash → h) ↔ cash < 20 := by
  constructor
  · intro h; have q := h False; simp [settlement] at q; exact q
  · intro h p hp; exact hp.resolve_right (by omega)

end Talmud.RentalAlternative
