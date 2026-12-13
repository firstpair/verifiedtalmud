import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:4:1-2. Yose answers the appeal to Rav’s first-day ruling by distinguishing fitness for others.
MODEL: Model the disqualification used in the reply, not an unrestricted permission to eat. Other possible users are indexed by natural numbers.
-/
namespace Talmud.CitronOtherUsers
open Catalog

def unavailable (v : Person) (own : Prop) (others : Nat → Prop) :=
  v=«rav» ∧ ¬own ∧ ∀ i, ¬others i

theorem difference (p : Prop) (f : Nat → Prop) :
    ¬p ∧ ¬unavailable «rav» p f ↔ ¬p ∧ ∃ i, f i := by
  simp [unavailable] <;> grind

theorem finiteTest (n : Nat) :
    ∃ f, (∀ i, i<n → ¬f i) ∧ ¬unavailable «rav» False f := by
  exact ⟨fun i => i=n,fun i h => Nat.ne_of_lt h,fun k => k.2.2 n rfl⟩

end Talmud.CitronOtherUsers
