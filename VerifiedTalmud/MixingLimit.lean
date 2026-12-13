import VerifiedTalmud.Catalog
/-! 103b:8–11. CAPACITY In positive tenths of an ephah, each vessel must be mixable on its own. -/
namespace Talmud.MixingLimit
open Catalog

def fits (p : Person) (n : Nat) := p = «shimon-bar-yochai» ∧ 0 < n ∧ n ≤ 60

theorem split (n : Nat) (h : 60 < n) :
    (∃ a b, a+b = n ∧ fits «shimon-bar-yochai» a ∧ fits «shimon-bar-yochai» b) ↔ n ≤ 120 := by
  simp only [fits, true_and]
  constructor
  · rintro ⟨a,b,h1,h2,h3⟩; omega
  · intro hn; exact ⟨60,n-60,by omega,by omega,by omega⟩

theorem sixtyOne (b : Nat) : (fits «shimon-bar-yochai» 60 ∧ fits «shimon-bar-yochai» b ∧ 60+b = 61) ↔ b = 1 := by
  simp [fits]; omega

end Talmud.MixingLimit
