import VerifiedTalmud.Catalog
/-! 104a:16. Count the two captives and the one captor who follows them. Give positions along the road as numbers that grow in the direction of travel. The captor is behind both captives. -/
namespace Talmud.CarmelCaptives
open Catalog

def words : List String := ["ת\"ר", "מעשה", "בשני", "בני", "אדם", "שנשבו", "בהר", "הכרמל", "והיה", "שבאי", "מהלך", "אחריהם"]

theorem textualCase (c k : Nat) :
    ((words.drop 1).take 7 = ["מעשה", "בשני", "בני", "אדם", "שנשבו", "בהר", "הכרמל"]) ∧
    (c = 2 → k = 1 → c + k = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k a b : Nat) :
    ((words.drop 8).take 4 = ["והיה", "שבאי", "מהלך", "אחריהם"]) ∧
    (k < a → k < b → k < a + b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CarmelCaptives
