import VerifiedTalmud.Catalog
/-! 76a:1. The dialogue begins in 75b:16 with Rav Beivai bar Abaye. Reconstruct Rav Pappi’s ancient premise about the route of passage solely as an assumption of his argument. Compare treating passage alone as sufficient with Rav Pappi’s additional condition in his reply to Rav Beivai. This models the textual dispute only. -/
namespace Talmud.PappisAnswerToBeivai
open Catalog

def words : List String := ["ממולאי", "אמריתו", "מילי", "מוליתא", "במקומה", "מבשלה", "שלא", "במקומה", "לא", "מבשלה"]

def context75bp16 : List String := ["ההוא", "עובדא", "דהוה", "במתא", "מחסיא", "שפייה", "מר", "בר", "רב", "אשי", "כקולמוס", "ואכשריה", "ההוא", "עובדא", "דהוה", "בפומבדיתא", "איסתתים", "גובתא", "דשכבת", "זרע", "ואפיק", "במקום", "קטנים", "סבר", "רב", "ביבי", "בר", "אביי", "לאכשורי", "אמר", "רב", "פפי", "משום", "דאתו"]
abbrev pappi1758 (passage usual : Bool) := passage && usual
def inPassage (p : Person) : Bool :=
  if p = «rav-bivi-b-abaye» then decide ((context75bp16.drop 24).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rav-pappi» then decide ((context75bp16.drop 30).take 2 = ["רב", "פפי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 4).take 2 = ["במקומה", "מבשלה"] ∧
     (words.drop 6).take 4 = ["שלא", "במקומה", "לא", "מבשלה"]) ∧
    (pappi1758 true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p u : Bool) :
    (inPassage «rav-bivi-b-abaye» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 0).take 4 = ["ממולאי", "אמריתו", "מילי", "מוליתא"] ∧
     (words.drop 6).take 4 = ["שלא", "במקומה", "לא", "מבשלה"]) ∧
    (p ≠ pappi1758 p u ↔ p = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases u <;> decide

end Talmud.PappisAnswerToBeivai
