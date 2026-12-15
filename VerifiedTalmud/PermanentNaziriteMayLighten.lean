import VerifiedTalmud.Catalog
/-! 4a:15. The flag marks a permanent nazirite as against a nazirite like Samson. He lightens it with a razor and brings three animals. He may not lighten his hair with a razor. -/
namespace Talmud.PermanentNaziriteMayLighten
open Catalog

def words : List String := ["גמ׳", "נזיר", "עולם", "מאן", "דכר", "שמיה", "חסורי", "מיחסרא", "והכי", "קתני", "האומר", "הריני", "נזיר", "עולם", "הרי", "זה", "נזיר", "מה", "בין", "נזיר", "עולם", "לנזיר", "שמשון", "נזיר", "עולם", "הכביד", "שערו", "מיקל", "בתער", "ומביא", "שלש", "בהמות", "ואם", "נטמא", "מביא", "קרבן", "טומאה", "נזיר", "שמשון", "הכביד", "שערו", "אינו", "מיקל", "בתער"]

abbrev mayUseRazor (permanent : Bool) : Bool := permanent
abbrev animals (permanent : Bool) : Nat := if permanent then 3 else 0

theorem textualCase  :
    ((words.drop 23).take 9 = ["נזיר", "עולם", "הכביד", "שערו", "מיקל", "בתער", "ומביא", "שלש", "בהמות"]) ∧
    (mayUseRazor true = true ∧ animals true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 7 = ["נזיר", "שמשון", "הכביד", "שערו", "אינו", "מיקל", "בתער"]) ∧
    (mayUseRazor false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermanentNaziriteMayLighten
