import VerifiedTalmud.Catalog
/-! 3a:11. The first flag records that the whole animal belongs to an Israelite. On the reading that “all” completes the requirement, anything less does not count. On the reading that “all” reduces the requirement, any share counts. Exclusion needs both a partial share and the first reading. -/
namespace Talmud.AllFillsOrReduces
open Catalog

def words : List String := ["איבעית", "אימא", "דכולי", "עלמא", "בכור", "רובא", "משמע", "מר", "סבר", "כל", "משמע", "למלויי", "אתא", "ומר", "סבר", "לגרועי", "אתא"]

abbrev counts (whole fills : Bool) := whole || !fills

theorem textualCase (w : Bool) :
    ((words.drop 7).take 6 = ["מר", "סבר", "כל", "משמע", "למלויי", "אתא"]) ∧
    (counts w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w f : Bool) :
    ((words.drop 13).take 4 = ["ומר", "סבר", "לגרועי", "אתא"]) ∧
    (counts w f = false ↔ w = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

end Talmud.AllFillsOrReduces
