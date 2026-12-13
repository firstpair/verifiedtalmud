import VerifiedTalmud.Catalog

namespace Talmud.BellScope
open Catalog
set_option autoImplicit false

/- Merge the clothing statement with the adult qualification
   in the reply to the objection against Rabbi Zeira. -/
def combined (neck cloth : Person) (adult garment allowed : Prop) :=
  neck = «rav-zera» ∧ cloth = «rabbi-ila-jerusalem» ∧
    (allowed ↔ garment ∨ ¬adult)

theorem excluded (a g p : Prop) (h : combined «rav-zera» «rabbi-ila-jerusalem» a g p) :
    ¬p ↔ a ∧ ¬g := by
  unfold combined at h
  grind

theorem age_matters (g x y : Prop)
    (adult : combined «rav-zera» «rabbi-ila-jerusalem» True g x)
    (child : combined «rav-zera» «rabbi-ila-jerusalem» False g y) :
    (x ↔ y) ↔ g := by
  unfold combined at adult child
  grind

theorem wealth_invariant (a g : Prop) (R : Bool → Prop)
    (h : ∀ rich, combined «rav-zera» «rabbi-ila-jerusalem» a g (R rich)) :
    R true ↔ R false :=
  (h true).2.2.trans (h false).2.2.symm

end Talmud.BellScope
