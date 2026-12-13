import VerifiedTalmud.Catalog
/-! Beitzah 23a:6–7. Analyze the correction to the message
sent to Todos of Rome. Distinguish resembling a sacrifice from being
one and restrict the stated counterfactual to the very same custom. -/
namespace Talmud.RomanGoat
open Catalog

def correction : List String := ["קדשים", "סלקא", "דעתך", "אלא", "אימא", "כעין", "קדשים:"]

def likeOffering (whole festival : Prop) := whole ∧ festival
def censured (p : Person) (whole festival : Prop) := likeOffering whole festival ∧ p ≠ «todos»
theorem exception (p : Person) : ¬censured p True True ↔ p = «todos» := by
  simp [censured,likeOffering]
theorem omitted (p : Person) (a b : Prop) :
    likeOffering a b ∧ ¬censured p a b ↔ a ∧ b ∧ p = «todos» := by
  unfold censured likeOffering
  grind
theorem difference : ∃ a b, likeOffering a b ∧ ¬censured «todos» a b := by
  exact ⟨True,True,by simp [censured,likeOffering]⟩

end Talmud.RomanGoat
