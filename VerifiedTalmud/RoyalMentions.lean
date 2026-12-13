import VerifiedTalmud.Catalog
/-! 49a:16–18. Compare two ways to count the references to kingship in the blessing for goodness. Separate the blessing’s own reference from those made on another blessing’s account. -/
namespace Talmud.RoyalMentions
open Catalog

def reads (who : Person) (own extra : Nat) :=
  own = 1 ∧ ((who = «rav-zera» ∧ own+extra = 2) ∨ (who = «rav-pappa» ∧ extra = 2))

theorem totals (a b c d : Nat) (h : reads «rav-zera» a b) (k : reads «rav-pappa» c d) :
    a+b+1 = c+d ∧ b = 1 ∧ d = 2 := by
  have q : «rav-zera» ≠ «rav-pappa» := by decide
  simp [reads,q,Ne.symm q] at *
  omega

theorem distinguish (a b : Nat) : ¬ (reads «rav-zera» a b ∧ reads «rav-pappa» a b) := by
  rintro ⟨h,k⟩
  have t := totals a b a b h k
  omega

theorem third (p : Person) (a b : Nat) (h : reads p a b) : a+b = 3 ↔ p = «rav-pappa» := by
  have q : «rav-zera» ≠ «rav-pappa» := by decide
  rcases h with ⟨rfl,⟨rfl,h⟩|⟨rfl,h⟩⟩ <;> simp [q] <;> omega

end Talmud.RoyalMentions
