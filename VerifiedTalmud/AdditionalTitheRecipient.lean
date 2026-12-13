import VerifiedTalmud.Catalog
/-! 86a:1. The corrected wording concerns allocation of the gift. -/
namespace Talmud.AdditionalTitheRecipient
open Catalog

def words : List String := ["תרומה", "לכהן", "ומעשר", "ראשון", "ללוי", "דברי", "רבי", "מאיר", "רבי", "אלעזר", "בן", "עזריה", "מתירו", "לכהן", "מתירו", "מכלל", "דאיכא", "מאן", "דאסר", "אלא", "אימא", "נותנו", "אף", "לכהן"]

inductive Gift where | teruma | first deriving DecidableEq
inductive Recipient where | priest | levite deriving DecidableEq
def gives (p : Person) (g : Gift) (r : Recipient) : Prop :=
  match g with
  | .teruma => r = .priest
  | .first => r = .levite ∨ p = «rabbi-elazar-b-azaryah»
theorem expansion (g : Gift) (r : Recipient) :
    (gives «rabbi-elazar-b-azaryah» g r ∧ ¬ gives «rabbi-meir» g r) ↔ g = .first ∧ r = .priest := by
  cases g <;> cases r <;> simp [gives] <;> decide
theorem retained (g : Gift) (r : Recipient) : gives «rabbi-meir» g r → gives «rabbi-elazar-b-azaryah» g r := by
  cases g <;> cases r <;> simp [gives]

end Talmud.AdditionalTitheRecipient
