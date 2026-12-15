import VerifiedTalmud.Catalog
/-! 47a:15–16. Measure growth in common units at purchase and resale. Multiply to avoid rounding the one-third threshold. Use the reply’s Syrian setting and restrict the claim to this route to liability. Assume full growth divisible into three equal units. -/
namespace Talmud.OneThirdBeforeResaleInSyria
open Catalog

def paragraph15 : List String := ["ת\"ש", "ישראל", "שלקח", "שדה", "מעובד", "כוכבים", "עד", "שלא", "הביאה", "שליש", "וחזר", "ומכרה", "לו", "משהביאה", "שליש", "חייבת", "במעשר", "שכבר", "נתחייבה", "נתחייבה", "אין", "לא", "נתחייבה", "לא"]
def paragraph16 : List String := ["הכא", "במאי", "עסקינן", "בסוריא", "וקסבר", "כיבוש", "יחיד", "לא", "שמיה", "כיבוש"]

def words : List String := paragraph15 ++ paragraph16
abbrev attached (purchase resale fullGrowth : Nat) := 3 * purchase < fullGrowth ∧ fullGrowth ≤ 3 * resale

theorem textualCase (p r g : Nat) :
    ((words.drop 6).take 13 = ["עד", "שלא", "הביאה", "שליש", "וחזר", "ומכרה", "לו", "משהביאה", "שליש", "חייבת", "במעשר", "שכבר", "נתחייבה"]) ∧
    (attached p r g → p < r) := by
  refine ⟨by decide, ?_⟩
  unfold attached; omega

theorem consequence (p r n : Nat) :
    ((words.drop 19).take 5 = ["נתחייבה", "אין", "לא", "נתחייבה", "לא"] ∧
     (words.drop 24).take 4 = ["הכא", "במאי", "עסקינן", "בסוריא"]) ∧
    (p < n → (attached p r (3*n) ↔ n ≤ r)) := by
  refine ⟨by decide, ?_⟩
  unfold attached; omega

end Talmud.OneThirdBeforeResaleInSyria
