import VerifiedTalmud.Catalog
/-! 40a:5. Losses are counted in half-kavs per kor: wheat and rice lose nine half-kavs, barley and millet nine kavs. Three se’ahs per kor, at six kavs to the se’ah and two half-kavs to the kav. -/
namespace Talmud.LossesAllowedForDepositedProduce
open Catalog

def words : List String := ["מתני׳", "המפקיד", "פירות", "אצל", "חבירו", "הרי", "זה", "יוציא", "לו", "חסרונות", "לחטים", "ולאורז", "תשעה", "חצאי", "קבין", "לכור", "לשעורין", "ולדוחן", "תשעה", "קבין", "לכור", "לכוסמין", "ולזרע", "פשתן", "שלש", "סאין", "לכור", "הכל", "לפי", "המדה", "והכל", "לפי", "הזמן"]

abbrev halfKavPerKav : Nat := 2
abbrev kavPerSeah : Nat := 6

theorem textualCase (w b : Nat) :
    ((words.drop 10).take 6 = ["לחטים", "ולאורז", "תשעה", "חצאי", "קבין", "לכור"]) ∧
    (w = 9 → b = 9 * halfKavPerKav → b = 2 * w) := by
  refine ⟨by decide, ?_⟩
  unfold halfKavPerKav
  omega

theorem consequence (s : Nat) :
    ((words.drop 21).take 6 = ["לכוסמין", "ולזרע", "פשתן", "שלש", "סאין", "לכור"]) ∧
    (s = 3 * kavPerSeah * halfKavPerKav → s = 36) := by
  refine ⟨by decide, ?_⟩
  unfold kavPerSeah halfKavPerKav
  omega

end Talmud.LossesAllowedForDepositedProduce
