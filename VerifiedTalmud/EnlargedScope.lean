import VerifiedTalmud.Catalog

namespace Talmud.EnlargedScope
open Catalog
set_option autoImplicit false

def extendsTo (p : Person) (old later : Nat → Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ ∃ x, later x ∧ ¬old x

theorem no_extension (a b : Nat → Prop) :
    ¬extendsTo «rabbi-yose-b-chalafta» a b ↔ ∀ x, b x → a x := by
  simp [extendsTo]

theorem extra_relative (a b : Nat → Prop) (k : Nat)
    (h : ∀ x, b x → a x) :
    extendsTo «rabbi-yose-b-chalafta» a (fun x => b x ∨ x = k) ↔ ¬a k := by
  constructor
  · rintro ⟨_,x,r,g⟩
    rcases r with e|rfl
    · exact (g (h x e)).elim
    · exact g
  · exact fun g => ⟨rfl,k,Or.inr rfl,g⟩

end Talmud.EnlargedScope
