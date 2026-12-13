import VerifiedTalmud.Catalog

namespace Talmud.OldImpurity
open Catalog
set_option autoImplicit false

def answer (p : Person) (t w c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (t<w ∧ t<c ∧ c<w)

theorem old (t w c : Nat) (x : answer «rabbi-yehudah-b-ilai» t w c) : t+2≤w ∧ ¬ answer «rabbi-yehudah-b-ilai» w t c := by
  unfold answer at *
  grind

theorem available (t w : Nat) : (∃ c, answer «rabbi-yehudah-b-ilai» t w c) ↔ t+2≤w := by
  unfold answer at *
  constructor
  · grind
  · intro h
    exact ⟨t+1, by grind⟩

end Talmud.OldImpurity
