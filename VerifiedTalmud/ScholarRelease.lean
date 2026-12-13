import VerifiedTalmud.Catalog

namespace Talmud.ScholarRelease
open Catalog
set_option autoImplicit false

def sequence (p : Person) (a b c d : Nat) := p=«mar-zutra-the-pious» ∧ a<b ∧ b<c ∧ c<d

theorem chain (a b c d : Nat) (h : sequence «mar-zutra-the-pious» a b c d) : a+3≤d ∧ a<c ∧ b<d := by
  unfold sequence at *
  grind

theorem overlap (a b c d : Nat) (h : sequence «mar-zutra-the-pious» a b c d) : 0<c-b ∧ (c-a)+(d-b)=(d-a)+(c-b) := by
  unfold sequence at *
  grind

end Talmud.ScholarRelease
