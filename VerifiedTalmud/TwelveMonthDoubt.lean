import VerifiedTalmud.Catalog

namespace Talmud.TwelveMonthDoubt
open Catalog
set_option autoImplicit false

def permission (p : Person) (i : Prop) (d t : Nat) := p=«rabbi-yose-b-chalafta» ∧ (d<12 ∧ d≤t ∧ (i ∨ 12≤t))

theorem interval (d t : Nat) : (permission «rabbi-yose-b-chalafta» True d t ∧ ¬ permission «rabbi-yose-b-chalafta» False d t) ↔ d≤t ∧ t<12 := by
  unfold permission at *
  grind

theorem eventual (d t : Nat) (h : permission «rabbi-yose-b-chalafta» True d t) : permission «rabbi-yose-b-chalafta» False d (t+(12-t)) ∧ (∀ n, permission «rabbi-yose-b-chalafta» False d (t+n) → 12-t≤n) := by
  unfold permission at *
  grind

end Talmud.TwelveMonthDoubt
