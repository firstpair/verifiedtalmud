import VerifiedTalmud.Catalog
/-! 6a:1. The flag says whether he takes himself. Not himself. -/
namespace Talmud.NotThatHeTakesHimself
open Catalog

def words : List String := ["לישני", "בתראי", "קמ\"ל", "הכא", "כתיב", "(דברים", "כד,", "א)", "כי", "יקח", "ולא", "שיקח", "את", "עצמו", "והכא", "כתיב", "(דברים", "כד,", "א)", "ושלחה", "ולא", "שישלח", "את", "עצמו:"]

abbrev valid3207 (self : Bool) : Bool := !self

theorem textualCase  :
    ((words.drop 8).take 6 = ["כי", "יקח", "ולא", "שיקח", "את", "עצמו"]) ∧
    (valid3207 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["ושלחה", "ולא", "שישלח", "את", "עצמו:"]) ∧
    (valid3207 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotThatHeTakesHimself
