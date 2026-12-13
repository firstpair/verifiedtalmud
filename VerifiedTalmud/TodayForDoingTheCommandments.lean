import VerifiedTalmud.Catalog
/-! 3a:11. Model Rabbi Yehoshua ben Levi’s two exclusions as constraints on timing, without promising payment. No single period is available both for performing the commands and for collecting the reward. In the two-period reading, changing periods and exchanging the two roles preserves eligibility. -/
namespace Talmud.TodayForDoingTheCommandments
open Catalog

def words : List String := ["ומי", "מצית", "אמרת", "הכי", "והא", "אמר", "רבי", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(דברים", "ז,", "יא)", "אשר", "אנכי", "מצוך", "היום", "היום", "לעשותם", "ולא", "למחר", "לעשותם", "היום", "לעשותם", "ולא", "היום", "ליטול", "שכר"]

def eligible (today doing : Bool) := if doing then today else !today

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 6).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (today : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 19).take 5 = ["היום", "לעשותם", "ולא", "למחר", "לעשותם"] ∧
     (words.drop 26).take 4 = ["ולא", "היום", "ליטול", "שכר"]) ∧
    (¬ (eligible today true = true ∧ eligible today false = true)) := by
  refine ⟨by decide, ?_⟩
  cases today <;> decide

theorem consequence (today doing : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 24).take 6 = ["היום", "לעשותם", "ולא", "היום", "ליטול", "שכר"]) ∧
    (eligible (!today) (!doing) = eligible today doing) := by
  refine ⟨by decide, ?_⟩
  cases today <;> cases doing <;> decide

end Talmud.TodayForDoingTheCommandments
