import VerifiedTalmud.Catalog
/-! 3b:15. Restrict the test to the connection discussed by Rav Yehudah in Rav’s name. With opening fixed, only the stated difference in attachment separates the cases. In the two-condition model an attachment without an opening supplies no liability on this ground. -/
namespace Talmud.NeckOpeningAndSeal
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "הפותח", "בית", "הצואר", "בשבת", "חייב", "חטאת", "מתקיף", "לה", "רב", "כהנא", "וכי", "מה", "בין", "זה", "למגופת", "חבית", "א\"ל", "זה", "חבור", "וזה", "אינו", "חבור"]

def relevant (joined opens : Bool) := joined && opens

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הפותח"]) else
  false

theorem textualCase (one other : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["הפותח", "בית", "הצואר", "בשבת"] ∧
     (words.drop 16).take 5 = ["מה", "בין", "זה", "למגופת", "חבית"]) ∧
    (relevant one true ≠ relevant other true ↔ one ≠ other) := by
  refine ⟨by decide, ?_⟩
  cases one <;> cases other <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 5 = ["זה", "חבור", "וזה", "אינו", "חבור"]) ∧
    (relevant a false = false ∧ (relevant a true = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NeckOpeningAndSeal
