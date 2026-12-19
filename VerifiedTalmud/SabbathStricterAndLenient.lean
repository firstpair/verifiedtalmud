import VerifiedTalmud.Catalog
/-! 62b:1. Each. Unintended liable. -/
namespace Talmud.SabbathStricterAndLenient
open Catalog

def words : List String := ["הכי", "תנא", "קמיה", "חומר", "בשבת", "משאר", "מצות", "חומר", "בשאר", "מצות", "מבשבת", "חומר", "בשבת", "שהשבת", "עשה", "שתים", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת", "מה", "שאין", "כן", "בשאר", "מצות", "חומר", "בשאר", "מצות", "שבשאר", "מצות", "שגג", "בלא", "מתכוין", "חייב", "מה", "שאין", "כן", "בשבת"]

abbrev each5292 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 10 = ["שהשבת", "עשה", "שתים", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (each5292 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 10 = ["שבשאר", "מצות", "שגג", "בלא", "מתכוין", "חייב", "מה", "שאין", "כן", "בשבת"]) ∧
    (each5292 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SabbathStricterAndLenient
