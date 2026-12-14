import VerifiedTalmud.Catalog
/-! 56b:3–4. The flags say the state requires shaving and brings an offering. Confirmed leprosy does both, so its days do not count toward the nazirite term; quarantine does neither, so its days count. Kinds of days: 0 the leper’s counting, 1 confirmed leprosy, 2 a zav, 3 a zava, 4 quarantine. The first two do not count toward the nazirite term; the other three do. -/
namespace Talmud.LeprosyDaysAndNaziriteCount
open Catalog

def paragraph3 : List String := ["אמרת", "לא", "אם", "אמרת", "בימי", "חלוטו", "שכן", "חלוטו", "טעון", "תגלחת", "ומביא", "קרבן", "לפיכך", "אין", "עולין", "תאמר", "בימי", "הסגרו", "שאין", "טעון", "תגלחת", "ואינו", "מביא", "קרבן", "לפיכך", "יעלו", "למנין"]
def paragraph4 : List String := ["מכאן", "אמרו", "ימי", "ספרו", "וימי", "גמרו", "אין", "עולין", "לו", "מן", "המנין", "אבל", "ימי", "הזב", "והזבה", "והסגרו", "של", "מצורע", "הרי", "אלו", "עולין", "לו"]

def words : List String := paragraph3 ++ paragraph4
abbrev daysCount (requiresShaving bringsOffering : Bool) : Bool := !requiresShaving && !bringsOffering
abbrev dayKindCounts (kind : Nat) : Bool := kind ≥ 2

theorem textualCase (s : Bool) :
    ((words.drop 6).take 6 = ["שכן", "חלוטו", "טעון", "תגלחת", "ומביא", "קרבן"]) ∧
    (daysCount true true = false ∧ daysCount false false = true ∧ daysCount s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 45).take 4 = ["הרי", "אלו", "עולין", "לו"]) ∧
    (dayKindCounts 0 = false ∧ dayKindCounts 1 = false ∧ dayKindCounts 2 = true ∧ dayKindCounts 3 = true ∧ dayKindCounts 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeprosyDaysAndNaziriteCount
