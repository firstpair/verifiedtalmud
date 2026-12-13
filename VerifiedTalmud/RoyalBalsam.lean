import VerifiedTalmud.Catalog

namespace Talmud.RoyalBalsam
open Catalog
set_option autoImplicit false

/-! Separate occasion for anointing from permission to use sacred oil.
The two-oil model is limited to the alternatives raised by the sugya. -/
inductive Oil where | sacred | balsam
  deriving DecidableEq
def occasion (line disputed : Person → Prop) (p : Person) (first : Prop) :=
  (line p ∧ first) ∨ disputed p
def compatible (line disputed : Person → Prop) (p : Person) (first : Prop) (o : Oil) :=
  occasion line disputed p first ∧ (o = .sacred → line p)

theorem northern (line dispute : Person → Prop) (p : Person) (h : ¬line p)
    (first : Prop) (o : Oil) :
    compatible line dispute p first o ↔ dispute p ∧ o = .balsam := by
  cases o <;> simp [compatible,occasion,h]

theorem necessary_dispute (line dispute : Person → Prop) (h : ¬line «yehu»)
    (first : Prop) :
    (∃ o, compatible line dispute «yehu» first o) ↔ dispute «yehu» := by
  simp [northern _ _ _ h]

theorem ancestry_matters (line dispute : Person → Prop) (d : line «king-david»)
    (j : ¬line «yehu») :
    compatible line dispute «king-david» True .sacred ∧
    ¬compatible line dispute «yehu» True .sacred := by
  simp [compatible,occasion,d,j]

theorem no_dispute_only_oil (line dispute : Person → Prop) (d : line «king-solomon»)
    (s : dispute «king-solomon») (j : ¬line «yehu») (k : dispute «yehu») :
    ¬∃ allowed : Prop → Prop, ∀ p first,
      (compatible line dispute p first .sacred ↔ allowed (dispute p)) := by
  rintro ⟨allowed,h⟩
  have a := h «king-solomon» False
  have b := h «yehu» True
  rw [show dispute «king-solomon» = dispute «yehu» from propext ⟨fun _ => k, fun _ => s⟩] at a
  simp [compatible,occasion,d,j,k,s] at a b
  exact b a

end Talmud.RoyalBalsam
