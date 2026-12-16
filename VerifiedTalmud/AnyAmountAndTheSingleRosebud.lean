import VerifiedTalmud.Catalog
/-! 90a:7. For the listed uses of foul odor, fine oil and purple dye, any positive amount suffices. Use arbitrary discrete units. Track whole buds separately from fragments. Positive material with zero intact buds meets a trace test but fails the stated count for a rosebud. -/
namespace Talmud.AnyAmountAndTheSingleRosebud
open Catalog

def words : List String := ["גמ׳", "פלפלת", "כל", "שהוא", "למאי", "חזיא", "לריח", "הפה:", "עיטרן", "כל", "שהוא:", "למאי", "חזיא", "לצילחתא:", "מיני", "בשמים", "כל", "שהן:", "ת\"ר", "המוציא", "ריח", "רע", "כל", "שהוא", "שמן", "טוב", "כל", "שהוא", "ארגמן", "כל", "שהוא", "ובתולת", "הוורד", "אחת:"]

abbrev trace250 (amount : Nat) := 0 < amount
abbrev buds250 (wholeBuds : Nat) := 1 ≤ wholeBuds

theorem textualCase (n k : Nat) :
    ((words.drop 20).take 11 = ["ריח", "רע", "כל", "שהוא", "שמן", "טוב", "כל", "שהוא", "ארגמן", "כל", "שהוא"]) ∧
    (trace250 n → trace250 (n + k) ∧ ¬ trace250 0) := by
  refine ⟨by decide, ?_⟩
  unfold trace250
  omega

theorem consequence (n : Nat) :
    ((words.drop 31).take 3 = ["ובתולת", "הוורד", "אחת:"]) ∧
    (n > 0 → trace250 n ∧ ¬ buds250 0 ∧ buds250 1) := by
  refine ⟨by decide, ?_⟩
  unfold trace250 buds250
  omega

end Talmud.AnyAmountAndTheSingleRosebud
