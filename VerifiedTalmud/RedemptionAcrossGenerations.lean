import VerifiedTalmud.Catalog
/-! 4b:5. The flag distinguishes the period in the wilderness from later generations. The premise keeps silver for human redemption in both. The argument transfers constancy across periods. The donkey retains its own medium of redemption, a sheep. -/
namespace Talmud.RedemptionAcrossGenerations
open Catalog

def words : List String := ["אלא", "אמר", "קרא", "(במדבר", "יח,", "טו)", "אך", "פדה", "תפדה", "את", "בכור", "האדם", "ואת", "בכור", "הבהמה", "הטמאה", "תפדה", "מה", "בכור", "אדם", "לא", "חלקת", "בין", "לדורות", "בין", "לאותה", "שעה", "בכסף", "אף", "בהמה", "טמאה", "לא", "תחלוק", "בו", "בין", "לדורות", "בין", "לאותה", "שעה", "בשה"]

inductive Firstborn where
  | human | donkey
  deriving DecidableEq
inductive Payment where
  | silver | sheep
  deriving DecidableEq
def redemption : Firstborn → Bool → Payment
  | .human, _ => .silver
  | .donkey, _ => .sheep

theorem textualCase (thenEra : Bool) :
    ((words.drop 17).take 11 = ["מה", "בכור", "אדם", "לא", "חלקת", "בין", "לדורות", "בין", "לאותה", "שעה", "בכסף"]) ∧
    (redemption .human thenEra = .silver) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (x : Firstborn) (era : Bool) :
    ((words.drop 28).take 12 = ["אף", "בהמה", "טמאה", "לא", "תחלוק", "בו", "בין", "לדורות", "בין", "לאותה", "שעה", "בשה"]) ∧
    (redemption x true = redemption x false ∧ (redemption x era = .sheep ↔ x = .donkey)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases era <;> decide

end Talmud.RedemptionAcrossGenerations
