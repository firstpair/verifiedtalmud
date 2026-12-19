import VerifiedTalmud.Catalog
/-! 32b:13–14. The proof for perseverance in prayer repeats the injunction to hope in the Lord. The second proof instead appeals to collective resolve for the people. Both practices call for strength. -/
namespace Talmud.EncouragementProoftexts
open Catalog

def paragraph13 : List String := ["תפלה", "מנין", "שנא'", "קוה", "אל", "ה'", "חזק", "ויאמץ", "לבך", "וקוה", "אל", "ה'"]
def paragraph14 : List String := ["דרך", "ארץ", "מנין", "שנא'", "(שמואל", "ב", "י,", "יב)", "חזק", "ונתחזק", "בעד", "עמנו", "וגו':"]

def words : List String := paragraph13 ++ paragraph14
inductive Practice where
  | prayer
  | work
def citesRepeatedHope : Practice → Bool
  | .prayer => true
  | .work => false

theorem textualCase  :
    ((words.drop 0).take 2 = ["תפלה", "מנין"] ∧
     (words.drop 3).take 9 = ["קוה", "אל", "ה'", "חזק", "ויאמץ", "לבך", "וקוה", "אל", "ה'"]) ∧
    (citesRepeatedHope .prayer = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Practice) :
    ((words.drop 12).take 3 = ["דרך", "ארץ", "מנין"] ∧
     (words.drop 20).take 4 = ["חזק", "ונתחזק", "בעד", "עמנו"]) ∧
    (citesRepeatedHope x = false ↔ x = .work) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [citesRepeatedHope]

end Talmud.EncouragementProoftexts
