import VerifiedTalmud.Catalog
/-! 5b:3. Rabbi Yehoshua’s report to the emperor repeats his original reply about the outstretched hand. Of the two gestures, only the first carries the claim about a face turned away. -/
namespace Talmud.JoshuaCourtGestures
open Catalog

def words : List String := ["ר'", "יהושע", "בן", "חנניה", "הוה", "קאי", "בי", "קיסר", "אחוי", "ליה", "ההוא", "אפיקורוסא", "עמא", "דאהדרינהו", "מריה", "לאפיה", "מיניה", "אחוי", "ליה", "ידו", "נטויה", "עלינו", "אמר", "ליה", "קיסר", "לר'", "יהושע", "מאי", "אחוי", "לך", "עמא", "דאהדרינהו", "מריה", "לאפיה", "מיניה", "ואנא", "מחוינא", "ליה", "ידו", "נטויה", "עלינו"]

def answer (hand : Bool) := if hand then "ידו נטויה עלינו" else "עמא דאהדרינהו מריה לאפיה מיניה"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "חנניה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 5 = ["אחוי", "ליה", "ידו", "נטויה", "עלינו"] ∧
     (words.drop 35).take 6 = ["ואנא", "מחוינא", "ליה", "ידו", "נטויה", "עלינו"]) ∧
    (answer true = "ידו נטויה עלינו" ∧ answer true ≠ answer false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 5 = ["עמא", "דאהדרינהו", "מריה", "לאפיה", "מיניה"]) ∧
    (answer h = "עמא דאהדרינהו מריה לאפיה מיניה" ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.JoshuaCourtGestures
