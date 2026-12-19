import VerifiedTalmud.Catalog
/-! 26a:1–2. Yes. Thirteen coins in my sheet. -/
namespace Talmud.ThirteenCoinsReturned
open Catalog

def paragraph1 : List String := ["ומיגנזו", "כולי", "עלמא", "כי", "אתי", "א\"ל", "ממאן", "נבעי"]
def paragraph2 : List String := ["כי", "ניחא", "נפשיה", "א\"ל", "שקולו", "תליסר", "מעי", "דציירי", "לי", "בסדינאי", "והדרו", "ליה", "לפלניא", "דשקלתינהו", "מיניה", "ולא", "איצטריכו", "לי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev coins3564 : Nat := 13

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומיגנזו", "כולי", "עלמא"]) ∧
    (coins3564 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["שקולו", "תליסר", "מעי", "דציירי", "לי", "בסדינאי"]) ∧
    (coins3564 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirteenCoinsReturned
