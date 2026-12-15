import VerifiedTalmud.Catalog
/-! 20a:19. The two domain flags use the same coding. Head and majority refer to presence in the drinking domain. Restrict to the cross-domain case in the cited mishna. -/
namespace Talmud.DrinkingAcrossTheBoundary
open Catalog

def words : List String := ["מותר", "להקריב", "לבאר", "וכו':", "תנן", "התם", "לא", "יעמוד", "אדם", "ברשות", "הרבים", "וישתה", "ברשות", "היחיד", "ברשות", "היחיד", "וישתה", "ברשות", "הרבים", "אלא", "אם", "כן", "מכניס", "ראשו", "ורובו", "למקום", "שהוא", "שותה"]

abbrev blocked (standing drinking head majority : Bool) := (standing != drinking) && !(head && majority)

theorem textualCase (s d h m : Bool) :
    ((words.drop 6).take 8 = ["לא", "יעמוד", "אדם", "ברשות", "הרבים", "וישתה", "ברשות", "היחיד"] ∧
     (words.drop 14).take 5 = ["ברשות", "היחיד", "וישתה", "ברשות", "הרבים"]) ∧
    (blocked s d h m = blocked d s h m) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> cases h <;> cases m <;> decide

theorem consequence (s h m : Bool) :
    ((words.drop 19).take 9 = ["אלא", "אם", "כן", "מכניס", "ראשו", "ורובו", "למקום", "שהוא", "שותה"]) ∧
    (blocked s (!s) h m = false ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> cases m <;> decide

end Talmud.DrinkingAcrossTheBoundary
