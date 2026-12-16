import VerifiedTalmud.Catalog
/-! 62a:3. True puts the breast above the fats. The two verses require opposite arrangements if read as strict vertical orders. The objection motivates the following distinction between carrying and waving. A reversal puts the breast above only if it started below. -/
namespace Talmud.TwoOrdersForTheBreastAndFat
open Catalog

def words : List String := ["מאי", "טעמא", "אילימא", "משום", "דכתיב", "(ויקרא", "י,", "טו)", "שוק", "התרומה", "וחזה", "התנופה", "על", "אשי", "החלבים", "יביאו", "להניף", "תנופה", "והכתיב", "(ויקרא", "ז,", "ל)", "את", "החלב", "על", "החזה", "יביאנו"]

abbrev readings720 (waveTop carryTop : Bool) := waveTop = true ∧ carryTop = false

theorem textualCase (p : Bool) :
    ((words.drop 8).take 10 = ["שוק", "התרומה", "וחזה", "התנופה", "על", "אשי", "החלבים", "יביאו", "להניף", "תנופה"] ∧
     (words.drop 22).take 5 = ["את", "החלב", "על", "החזה", "יביאנו"]) ∧
    (¬ readings720 p p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 18).take 9 = ["והכתיב", "(ויקרא", "ז,", "ל)", "את", "החלב", "על", "החזה", "יביאנו"]) ∧
    (readings720 (!p) p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoOrdersForTheBreastAndFat
