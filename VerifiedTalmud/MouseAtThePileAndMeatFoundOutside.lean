import VerifiedTalmud.Catalog
/-! 9b:10–12. Compare the mouse taking directly from a pile with purchase from an unidentified shop. Assume both kinds are present. Count equally weighted sources and require a strict majority. -/
namespace Talmud.MouseAtThePileAndMeatFoundOutside
open Catalog

def paragraph10 : List String := ["תשע", "ציבורין", "של", "מצה", "ואחד", "של", "חמץ", "ואתא", "עכבר", "ושקל", "ולא", "ידעינן", "אי", "מצה", "שקל", "אי", "חמץ", "שקל", "היינו", "תשע", "חנויות", "פירש", "ואתא", "עכבר", "ושקל", "היינו", "סיפא"]
def paragraph11 : List String := ["דתנן", "תשע", "חנויות", "כולן", "מוכרין", "בשר", "שחוטה", "ואחת", "מוכרת", "בשר", "נבלה", "ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאיזה", "מהן", "לקח", "ספיקו", "אסור"]
def paragraph12 : List String := ["ובנמצא", "הלך", "אחר", "הרוב"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev presumePermitted (detached : Bool) (good bad : Nat) := detached = true ∧ bad < good

theorem textualCase  :
    ((words.drop 0).take 7 = ["תשע", "ציבורין", "של", "מצה", "ואחד", "של", "חמץ"] ∧
     (words.drop 18).take 3 = ["היינו", "תשע", "חנויות"] ∧
     (words.drop 38).take 10 = ["ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאיזה", "מהן", "לקח", "ספיקו", "אסור"]) ∧
    (¬ presumePermitted false 9 1 ∧ presumePermitted true 9 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g b : Nat) :
    ((words.drop 48).take 4 = ["ובנמצא", "הלך", "אחר", "הרוב"]) ∧
    (g + b = 10 → (presumePermitted true g b ↔ 6 ≤ g)) := by
  refine ⟨by decide, ?_⟩
  simp only [presumePermitted, true_and] <;> omega

end Talmud.MouseAtThePileAndMeatFoundOutside
