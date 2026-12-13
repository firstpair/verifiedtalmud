import VerifiedTalmud.Catalog
/-! 41b:3–4. Two witnesses know the answer. A third is present. Isolate the effect of uncertainty by holding the other conditions fixed. -/
namespace Talmud.InterrogationSplit
open Catalog

def accepts (reader : Person) (thirdKnows : Prop) :=
  (reader = «rav-sheshet» ∧ thirdKnows) ∨ reader = «rava»

def groups (authority : Person) := authority = «rabbi-akiva»

theorem boundary (p : Prop) : (accepts «rav-sheshet» p ↔ accepts «rava» p) ↔ p := by
  have h : «rav-sheshet» ≠ «rava» := by decide
  simp [accepts, h]

theorem analogies (p : Prop) : accepts «rav-sheshet» p ↔ (groups «rabbi-akiva» → p) := by
  have h : «rav-sheshet» ≠ «rava» := by decide
  simp [accepts, groups, h]

theorem uniqueReader (reader : Person) : accepts reader False ↔ reader = «rava» := by
  simp [accepts]

end Talmud.InterrogationSplit
