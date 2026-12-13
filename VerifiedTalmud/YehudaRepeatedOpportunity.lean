import VerifiedTalmud.Catalog
/-! 86b:8. With both opportunities resisted, Rav Yehuda’s example still requires the same woman, season of life and place. Within this example, the second response can change the outcome precisely when the first response and all three circumstances already qualify. -/
namespace Talmud.YehudaRepeatedOpportunity
open Catalog

def words : List String := ["היכי", "דמי", "בעל", "תשובה", "אמר", "רב", "יהודה", "כגון", "שבאת", "לידו", "דבר", "עבירה", "פעם", "ראשונה", "ושניה", "וניצל", "הימנה", "מחוי", "רב", "יהודה", "באותה", "אשה", "באותו", "פרק", "באותו", "מקום"]

def exampleCase (first second person time place : Bool) := first && second && person && time && place

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (p t l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 5 = ["פעם", "ראשונה", "ושניה", "וניצל", "הימנה"] ∧
     (words.drop 20).take 6 = ["באותה", "אשה", "באותו", "פרק", "באותו", "מקום"]) ∧
    (exampleCase true true p t l = true ↔ p = true ∧ t = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> cases l <;> decide

theorem consequence (f p t l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 12).take 5 = ["פעם", "ראשונה", "ושניה", "וניצל", "הימנה"]) ∧
    (exampleCase f true p t l ≠ exampleCase f false p t l ↔ f = true ∧ p = true ∧ t = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> cases t <;> cases l <;> decide

end Talmud.YehudaRepeatedOpportunity
