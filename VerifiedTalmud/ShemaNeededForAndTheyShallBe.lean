import VerifiedTalmud.Catalog
/-! 13a:34–35. The flags say whether the Torah may be said in any tongue and whether “and they shall be” would otherwise restrict it. “Shema” is needed because of “and they shall be”. -/
namespace Talmud.ShemaNeededForAndTheyShallBe
open Catalog

def paragraph34 : List String := ["למימרא", "דסברי", "רבנן", "דכל", "התורה", "כולה", "בלשון", "הקודש", "נאמרה", "דאי", "סלקא", "דעתך", "בכל", "לשון", "נאמרה", "שמע", "דכתב", "רחמנא", "למה", "לי"]
def paragraph35 : List String := ["איצטריך", "משום", "דכתיב", "והיו:"]

def words : List String := paragraph34 ++ paragraph35
abbrev needed2443 (torahInAnyTongue vehayu : Bool) : Bool := !torahInAnyTongue || vehayu

theorem textualCase  :
    ((words.drop 9).take 11 = ["דאי", "סלקא", "דעתך", "בכל", "לשון", "נאמרה", "שמע", "דכתב", "רחמנא", "למה", "לי"]) ∧
    (needed2443 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["איצטריך", "משום", "דכתיב", "והיו:"]) ∧
    (needed2443 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShemaNeededForAndTheyShallBe
