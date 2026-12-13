import VerifiedTalmud.Catalog

namespace Talmud.CisternDomains
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:6:2.
MODELING: Compare an iron requirement with a functional separation criterion that permits reeds. Restrict to two materials and assume both readings require no cross-flow. The latter condition is explicit alongside the reed case. -/

def accepts (p : Person) (iron crossFlow : Prop) :=
  ¬ crossFlow ∧ ((p = «rabbi-yochanan-b-napacha» ∧ iron) ∨ p = «rabbi-yose-b-chanina»)

theorem separates (i f : Prop) :
    accepts «rabbi-yose-b-chanina» i f ∧ ¬ accepts «rabbi-yochanan-b-napacha» i f ↔
    ¬ i ∧ ¬ f := by
  have e : «rabbi-yochanan-b-napacha» ≠ «rabbi-yose-b-chanina» := by decide
  by_cases h : f <;> simp [accepts,e,Ne.symm e,h]

theorem nesting (i f : Prop) :
    accepts «rabbi-yochanan-b-napacha» i f → accepts «rabbi-yose-b-chanina» i f := by
  exact fun h => ⟨h.1,Or.inr rfl⟩

theorem materialAlone :
    ¬ ∃ rule : Prop → Prop, ∀ f, (rule False ↔ accepts «rabbi-yose-b-chanina» False f) := by
  rintro ⟨rule,h⟩
  have a := h True
  have b := h False
  simp [accepts] at a b
  exact a b

end Talmud.CisternDomains
