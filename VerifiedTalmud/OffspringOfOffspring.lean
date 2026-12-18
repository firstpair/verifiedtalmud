import VerifiedTalmud.Catalog
/-! 16b:1. Generation 1 is direct offspring; the flag says whether offspring replaced the mothers. One generation more. -/
namespace Talmud.OffspringOfOffspring
open Catalog

def words : List String := ["ולדותיהן", "פטורין", "ולדי", "ולדותיהן", "חייבין", "העמיד", "ולדותיהן", "תחת", "אמותיהן", "ולדי", "ולדות", "פטורין", "וולדי", "וולדי", "וולדות", "חייבים", "רשב\"ג", "אומר", "אפילו", "עד", "עשרה", "פטורים", "שאחריותן", "לעובד", "כוכבים"]

abbrev exempt2910 (generation : Nat) (established : Bool) : Bool := if established then generation ≤ 2 else generation ≤ 1

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולדותיהן", "פטורין", "ולדי", "ולדותיהן", "חייבין"]) ∧
    (exempt2910 1 false = true ∧ exempt2910 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["העמיד", "ולדותיהן", "תחת", "אמותיהן", "ולדי", "ולדות", "פטורין"]) ∧
    (exempt2910 2 true = true ∧ exempt2910 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OffspringOfOffspring
