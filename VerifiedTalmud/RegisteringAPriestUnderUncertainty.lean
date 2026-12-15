import VerifiedTalmud.Catalog
/-! 89a:1–3. For the proposed eater of the breast and leg, prior observance prevents new registration in the Paschal branch. With no prior observance the peace-offering branch leaves the obligation unmet. Test both possible identities. -/
namespace Talmud.RegisteringAPriestUnderUncertainty
open Catalog

def paragraph1 : List String := ["משום", "דאיכא", "חזה", "ושוק", "דכהנים", "הוא", "דאכלי", "ליה"]
def paragraph2 : List String := ["וניתי", "כל", "חד", "וחד", "כהן", "בהדיה"]
def paragraph3 : List String := ["האי", "כהן", "היכי", "דמי", "אי", "דעביד", "פסח", "דילמא", "האי", "פסח", "הוא", "ונמצא", "פסח", "נאכל", "שלא", "למנויו", "ואי", "דלא", "עביד", "פסח", "דילמא", "שלמים", "הוא", "ולא", "עביד", "פסח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev problem (prior paschal : Bool) := (prior && paschal) || (!prior && !paschal)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 8 = ["משום", "דאיכא", "חזה", "ושוק", "דכהנים", "הוא", "דאכלי", "ליה"] ∧
     (words.drop 8).take 6 = ["וניתי", "כל", "חד", "וחד", "כהן", "בהדיה"] ∧
     (words.drop 18).take 12 = ["אי", "דעביד", "פסח", "דילמא", "האי", "פסח", "הוא", "ונמצא", "פסח", "נאכל", "שלא", "למנויו"]) ∧
    (problem true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (prior : Bool) :
    ((words.drop 30).take 10 = ["ואי", "דלא", "עביד", "פסח", "דילמא", "שלמים", "הוא", "ולא", "עביד", "פסח"]) ∧
    (problem prior true = true ∨ problem prior false = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

end Talmud.RegisteringAPriestUnderUncertainty
