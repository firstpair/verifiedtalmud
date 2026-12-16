import VerifiedTalmud.Catalog
/-! 10a:14. Unlike renewing grooves, making an opening of the same diameter requires no further cutting. The measure is added diameter. The reply takes the desired diameter to exceed the existing one by a small positive increment. -/
namespace Talmud.WideningTheEyeOfAnOldMillstone
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "מכבשין", "מנקר", "ריחיא", "היינו", "דמשכחת", "לה", "בישנה", "אלא", "למאן", "דאמר", "בת", "עינא", "ישנה", "בת", "עינא", "למה", "לה", "כגון", "דקא", "בעי", "לארווחי", "טפי", "פורתא"]

abbrev cut731 (existing target : Nat) := target - existing

theorem textualCase (d t : Nat) :
    ((words.drop 10).take 10 = ["אלא", "למאן", "דאמר", "בת", "עינא", "ישנה", "בת", "עינא", "למה", "לה"]) ∧
    (cut731 d t = 0 ↔ t ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold cut731
  omega

theorem consequence (d n : Nat) :
    ((words.drop 20).take 6 = ["כגון", "דקא", "בעי", "לארווחי", "טפי", "פורתא"]) ∧
    (0 < d → 0 < n → cut731 d (d + n) = n ∧ 0 < cut731 d (d + n)) := by
  refine ⟨by decide, ?_⟩
  unfold cut731
  omega

end Talmud.WideningTheEyeOfAnOldMillstone
