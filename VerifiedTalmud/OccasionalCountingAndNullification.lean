import VerifiedTalmud.Catalog
/-! 81a:10–11. Counted and weighed indicate available modes of sale. The narrow reading protects exclusively counted items. Apply the two tests conditionally to the introduced mixture. Leave the actual marketing practice open. -/
namespace Talmud.OccasionalCountingAndNullification
open Catalog

def paragraph10 : List String := ["אמר", "ליה", "והלא", "אני", "שונה", "חתיכה", "בחתיכות", "עולה", "מי", "סברת", "כל", "שדרכו", "לימנות", "שנינו", "את", "שדרכו", "לימנות", "שנינו"]
def paragraph11 : List String := ["מאי", "היא", "דתנן", "מי", "שהיו", "לו", "חבילי", "תלתן", "של", "כלאי", "הכרם", "ידלקו", "נתערבו", "באחרות"]

def words : List String := paragraph10 ++ paragraph11
abbrev protectedFromNullification (broad counted weighed : Bool) := counted && (broad || !weighed)

theorem textualCase (c w : Bool) :
    ((words.drop 5).take 3 = ["חתיכה", "בחתיכות", "עולה"] ∧
     (words.drop 8).take 10 = ["מי", "סברת", "כל", "שדרכו", "לימנות", "שנינו", "את", "שדרכו", "לימנות", "שנינו"]) ∧
    (protectedFromNullification true c w ≠ protectedFromNullification false c w ↔ c = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (b : Bool) :
    ((words.drop 21).take 11 = ["מי", "שהיו", "לו", "חבילי", "תלתן", "של", "כלאי", "הכרם", "ידלקו", "נתערבו", "באחרות"]) ∧
    (protectedFromNullification b true false = true ∧ protectedFromNullification b false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OccasionalCountingAndNullification
