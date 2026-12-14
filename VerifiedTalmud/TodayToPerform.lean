import VerifiedTalmud.Catalog
/-! 4b:14. A true flag denotes today and a false flag tomorrow. The two clauses assign them to different days. -/
namespace Talmud.TodayToPerform
open Catalog

def words : List String := ["יום", "מעיד", "טרף", "בעגל", "סימן:", "גופא", "אמר", "רבי", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(דברים", "ז,", "יא)", "אשר", "אנכי", "מצוך", "היום", "לעשותם", "היום", "לעשותם", "ולא", "למחר", "לעשותם", "היום", "לעשותם", "ולא", "היום", "ליטול", "שכרן"]

abbrev doing (today : Bool) := today
abbrev reward (today : Bool) := !today

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 8).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 21).take 5 = ["היום", "לעשותם", "ולא", "למחר", "לעשותם"]) ∧
    (doing t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 6 = ["היום", "לעשותם", "ולא", "היום", "ליטול", "שכרן"]) ∧
    (doing t ≠ reward t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TodayToPerform
