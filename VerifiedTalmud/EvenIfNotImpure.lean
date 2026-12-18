import VerifiedTalmud.Catalog
/-! 100b:12. The flag says whether consecrated in a vessel. No redemption. -/
namespace Talmud.EvenIfNotImpure
open Catalog

def words : List String := ["והא", "נטמאו", "תנן", "הוא", "הדין", "דאף", "על", "גב", "דלא", "נטמאו", "ואיידי", "דקא", "בעי", "מיתנא", "סיפא", "משקידשו", "בכלי", "אין", "להן", "פדיון", "דאפילו", "נטמאו", "נמי", "לא", "תנא", "נמי", "רישא", "שנטמאו", "עד", "שלא", "קדשו", "בכלי"]

abbrev redeemed2924 (consecrated : Bool) : Bool := !consecrated

theorem textualCase  :
    ((words.drop 0).take 10 = ["והא", "נטמאו", "תנן", "הוא", "הדין", "דאף", "על", "גב", "דלא", "נטמאו"]) ∧
    (redeemed2924 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["משקידשו", "בכלי", "אין", "להן", "פדיון"]) ∧
    (redeemed2924 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenIfNotImpure
