import VerifiedTalmud.Catalog
/-! Sanhedrin 91a:14–16. Geviha’s reply before Alexander.
The claimants are identified by family heads. The appeal to equal descent is
distinct from the reply invoking lifetime settlement. This models the argument
in the narrative, not contemporary inheritance law. -/
namespace Talmud.AbrahamSettlement
open Catalog

def claims (p : Person) := p = «ishmael» ∨ p = «keturah»
def verse (father son : Person) := father = «abraham» ∧ (son = «ishmael» ∨ son = «isaac»)
def openClaim (p : Person) (settled : Prop) := claims p ∧ ¬settled
theorem quoted (p : Person) : claims p ∧ verse «abraham» p ↔ p = «ishmael» := by
  have : «keturah» ≠ «isaac» := by decide
  unfold claims verse
  grind
theorem missing (p : Person) : verse «abraham» p ∧ ¬claims p ↔ p = «isaac» := by
  have : «isaac» ≠ «ishmael» := by decide
  have : «isaac» ≠ «keturah» := by decide
  unfold verse claims
  grind
theorem commonDefense (s : Prop) :
    (¬openClaim «ishmael» s ∧ ¬openClaim «keturah» s) ↔ s := by
  simp [openClaim,claims]
theorem compatibility : verse «abraham» «ishmael» ∧ verse «abraham» «isaac» ∧ ¬openClaim «ishmael» True := by
  simp [verse,openClaim]

end Talmud.AbrahamSettlement
