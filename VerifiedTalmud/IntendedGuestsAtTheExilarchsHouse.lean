import VerifiedTalmud.Catalog
/-! 40a:1–2. Fix the delivery from outside the limit and track only the intended-recipient objection. Named means individually intended and scholar means a member of the group included by the second opinion. -/
namespace Talmud.IntendedGuestsAtTheExilarchsHouse
open Catalog

def paragraph1 : List String := ["אלא", "מחוץ", "לתחום", "אתא", "מאן", "דאכל", "סבר", "הבא", "בשביל", "ישראל", "זה", "מותר", "לישראל", "אחר"]
def paragraph2 : List String := ["ומאן", "דלא", "אכל", "סבר", "כל", "דאתי", "לבי", "ריש", "גלותא", "אדעתא", "דכולהו", "רבנן", "אתי"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEat (named scholar inclusive : Bool) := !(named || (inclusive && scholar))

theorem textualCase (n s : Bool) :
    ((words.drop 7).take 7 = ["הבא", "בשביל", "ישראל", "זה", "מותר", "לישראל", "אחר"] ∧
     (words.drop 23).take 4 = ["אדעתא", "דכולהו", "רבנן", "אתי"]) ∧
    (mayEat n s false ≠ mayEat n s true ↔ n = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

theorem consequence (n s : Bool) :
    ((words.drop 18).take 9 = ["כל", "דאתי", "לבי", "ריש", "גלותא", "אדעתא", "דכולהו", "רבנן", "אתי"]) ∧
    (mayEat n s true = true ↔ n = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.IntendedGuestsAtTheExilarchsHouse
