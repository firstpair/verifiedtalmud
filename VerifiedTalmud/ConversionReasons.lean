import VerifiedTalmud.Catalog
/-! Yevamot 48b:15. SOURCE: Yose points to lack of expertise and
Abba Hanan reports an explanation in terms of intention. MODEL:
independent flags for two proposed explanations. No causal claim or
generalization about actual people is made. -/
namespace Talmud.ConversionReasons
open Catalog

def account (p : Person) (expert onlyFear : Bool) :=
  (p = «rabbi-yose-b-chalafta» ∧ expert = false) ∨ (p = «abba-hanan» ∧ onlyFear = true)

theorem knowledge (k f : Bool) : account «rabbi-yose-b-chalafta» k f ↔ k = false := by
  have h : «rabbi-yose-b-chalafta» ≠ «abba-hanan» := by decide
  simp [account,h]

theorem motive (k f : Bool) : account «abba-hanan» k f ↔ f = true := by
  have h : «abba-hanan» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [account,h]

theorem agreement (k f : Bool) :
    (account «rabbi-yose-b-chalafta» k f ↔ account «abba-hanan» k f) ↔ k ≠ f := by
  rw [knowledge, motive]
  cases k <;> cases f <;> simp

theorem independence : (account «rabbi-yose-b-chalafta» false false ∧ ¬account «abba-hanan» false false) ∧
    (account «abba-hanan» true true ∧ ¬account «rabbi-yose-b-chalafta» true true) := by simp [knowledge,motive]

end Talmud.ConversionReasons
