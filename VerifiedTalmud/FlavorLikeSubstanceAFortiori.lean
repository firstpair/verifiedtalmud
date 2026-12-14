import VerifiedTalmud.Catalog
/-! 37a:7–8. The nazirite’s ban is not permanent, does not ban benefit and can be released, yet flavor counts as substance; diverse kinds are stricter on all three counts. The same holds for orla on two of the three counts. -/
namespace Talmud.FlavorLikeSubstanceAFortiori
open Catalog

def paragraph7 : List String := ["ומה", "נזיר", "שאין", "איסורו", "איסור", "עולם", "ואין", "איסורו", "איסור", "הנאה", "ויש", "היתר", "לאיסורו", "עשה", "בו", "טעם", "כעיקר", "כלאי", "הכרם", "שאיסורן", "איסור", "עולם", "ואיסורן", "איסור", "הנייה", "ואין", "היתר", "לאיסורן", "אינו", "דין", "שיעשה", "בו", "טעם", "כעיקר"]
def paragraph8 : List String := ["והוא", "הדין", "לערלה", "בשתים"]

def words : List String := paragraph7 ++ paragraph8
abbrev strictness (permanent benefitBanned noRelease : Bool) : Nat := permanent.toNat + benefitBanned.toNat + noRelease.toNat

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומה", "נזיר", "שאין", "איסורו", "איסור", "עולם"]) ∧
    (strictness false false false = 0 ∧ strictness true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 4 = ["והוא", "הדין", "לערלה", "בשתים"]) ∧
    (strictness false true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlavorLikeSubstanceAFortiori
