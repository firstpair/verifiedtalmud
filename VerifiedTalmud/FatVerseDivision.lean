import VerifiedTalmud.Catalog
/-! 23a:17. The dispute concerns what needs an explicit verse, as distinct from the underlying status of the fat. -/
namespace Talmud.FatVerseDivision
open Catalog

inductive Topic where | purity | permission deriving DecidableEq
def requiresVerse (p : Person) (q : Topic) :=
  if p = «rabbi-yose-hagelili» then q = .permission else q = .purity
theorem complementary (q : Topic) :
    requiresVerse «rabbi-yose-hagelili» q ↔ ¬ requiresVerse «rabbi-akiva» q := by
  have h : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  cases q <;> simp [requiresVerse,h]
theorem scopes (a b : Topic) : (requiresVerse «rabbi-yose-hagelili» a ∧ requiresVerse «rabbi-akiva» b) ↔
    a = .permission ∧ b = .purity := by
  have h : «rabbi-akiva» ≠ «rabbi-yose-hagelili» := by decide
  simp [requiresVerse,h]

end Talmud.FatVerseDivision
