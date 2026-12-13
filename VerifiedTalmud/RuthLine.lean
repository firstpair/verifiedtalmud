import VerifiedTalmud.Catalog

namespace Talmud.RuthLine
open Catalog
set_option autoImplicit false

/-! SOURCE 10b:18. Generation indices measure steps in the cited
pedigree. The two intermediate sons are not identified by name. -/
def reported (g : Person → Nat) :=
  g «eglon» = g «balaq» + 2 ∧ g «ruth» = g «eglon» + 2

theorem distance (g : Person → Nat) (h : reported g) :
    g «ruth» = g «balaq» + 4 ∧ g «balaq» + g «ruth» = 2 * g «eglon» := by
  unfold reported at h
  omega

theorem recover (g : Person → Nat) :
    reported g ↔ g «ruth» = g «balaq» + 4 ∧ g «balaq» + g «ruth» = 2 * g «eglon» := by
  unfold reported
  omega

theorem shared_endpoints (g h : Person → Nat) (a : reported g) (b : reported h) :
    g «balaq» = h «balaq» ↔ g «eglon» = h «eglon» ∧ g «ruth» = h «ruth» := by
  unfold reported at a b
  omega

theorem broad_descent_insufficient (n : Nat) :
    ∃ g, g «balaq» = n ∧ g «balaq» < g «eglon» ∧ g «eglon» < g «ruth» ∧
      g «ruth» = g «balaq» + 4 ∧ ¬reported g := by
  refine ⟨fun p => if p = «balaq» then n else if p = «eglon» then n+1 else n+4, ?_⟩
  simp [reported,show «ruth» ≠ «balaq» by decide,show «ruth» ≠ «eglon» by decide,
    show «eglon» ≠ «balaq» by decide] <;> omega

end Talmud.RuthLine
