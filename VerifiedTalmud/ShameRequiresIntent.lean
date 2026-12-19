import VerifiedTalmud.Catalog
/-! 86b:1–2. The flag says whether he intended. Exempt from shame unless intended. -/
namespace Talmud.ShameRequiresIntent
open Catalog

def paragraph1 : List String := ["דמיכלמו", "ליה", "ומיכלם:"]
def paragraph2 : List String := ["מתני׳", "המבייש", "את", "הערום", "המבייש", "את", "הסומא", "והמבייש", "את", "הישן", "חייב", "וישן", "שבייש", "פטור", "נפל", "מן", "הגג", "והזיק", "ובייש", "חייב", "על", "הנזק", "ופטור", "על", "הבושת", "עד", "שיהא", "מתכוין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev shameLiable3498 (intended : Bool) : Bool := intended

theorem textualCase  :
    ((words.drop 0).take 3 = ["דמיכלמו", "ליה", "ומיכלם:"]) ∧
    (shameLiable3498 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 14 = ["נפל", "מן", "הגג", "והזיק", "ובייש", "חייב", "על", "הנזק", "ופטור", "על", "הבושת", "עד", "שיהא", "מתכוין:"]) ∧
    (shameLiable3498 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShameRequiresIntent
