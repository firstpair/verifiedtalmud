import VerifiedTalmud.Catalog
/-! 33b:10. The teaching requires a road and settled country. The abbreviation names Rabbi Eliezer ben Yaakov but does not distinguish the two catalog entries. Even on a road through a settlement the terrain must be plain rather than hilly. This reading treats the verse as directions. -/
namespace Talmud.RoadSettlementAndPlain
open Catalog

def words : List String := ["רבי", "אליעזר", "ב\"י", "אומר", "לא", "בא", "הכתוב", "אלא", "להראות", "להן", "דרך", "בשניה", "כדרך", "שהראה", "להן", "בראשונה", "דרך", "בדרך", "לכו", "ולא", "בשדות", "וכרמים", "היושב", "בישוב", "לכו", "ולא", "במדברות", "בערבה", "בערבה", "לכו", "ולא", "בהרים", "וגבעות"]

abbrev route (road settled plain : Bool) := road && settled && plain

theorem textualCase (r s p : Bool) :
    ((words.drop 16).take 6 = ["דרך", "בדרך", "לכו", "ולא", "בשדות", "וכרמים"] ∧
     (words.drop 22).take 5 = ["היושב", "בישוב", "לכו", "ולא", "במדברות"]) ∧
    (route false s p = false ∧ route r false p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 6 = ["בערבה", "בערבה", "לכו", "ולא", "בהרים", "וגבעות"]) ∧
    (route true true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RoadSettlementAndPlain
