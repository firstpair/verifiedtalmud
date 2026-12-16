import VerifiedTalmud.Catalog
/-! 104a:15. Restrict the model to analogies with at least one free term. Under the stated rule a one-sided analogy must withstand a distinguishing objection. The named materials characterize the distinct purification procedure. A distinction blocks the one-sided inference without deciding the target rule by itself. -/
namespace Talmud.TheObjectionToTheFootAnalogy
open Catalog

def words : List String := ["וכי", "לא", "מופני", "מאי", "פירכא", "איכא", "איכא", "למיפרך", "מה", "למצורע", "שכן", "טעון", "עץ", "ארז", "ואזוב", "ושני", "תולעת:"]

abbrev analogy326 (bothFree distinction : Bool) := bothFree || !distinction
abbrev materials326 := words.drop 12

theorem textualCase (d : Bool) :
    ((words.drop 0).take 6 = ["וכי", "לא", "מופני", "מאי", "פירכא", "איכא"]) ∧
    (analogy326 false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 8).take 9 = ["מה", "למצורע", "שכן", "טעון", "עץ", "ארז", "ואזוב", "ושני", "תולעת:"]) ∧
    (materials326 = ["עץ","ארז","ואזוב","ושני","תולעת:"] ∧ analogy326 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheObjectionToTheFootAnalogy
