import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69b:4–5. The number is the days since the kamka was made; the remedy needs kamka on which forty days have not yet passed. The first flag says the loaves are barley soaked in kamka, the second that they are wheat soaked in honey. Rav Aha of Difti asked Ravina whether the barley remedy would not make the heart flutter more; Ravina answered that it was meant for a heavy heart. Ravina is left unnamed because the catalog cannot tell which Ravina this is. -/
namespace Talmud.BarleyLoavesForThePalpitatingHeart
open Catalog

def paragraph4 : List String := ["לפירחא", "דליבא", "ליתי", "תלת", "ברושייאתא", "דשערי", "ונשטרינהו", "בכמכא", "דלא", "עבר", "עילויה", "ארבעין", "יומין", "וניכול", "ונשתי", "אבתרייהו", "חמרא", "מרקא", "א\"ל", "רב", "אחא", "מדיפתי", "לרבינא", "וכל", "שכן", "דפרח", "ליביה", "אמר", "ליה", "אנא", "ליוקרא", "דליבא", "אמרי"]
def paragraph5 : List String := ["לפירחא", "דליבא", "ליתי", "תלת", "ברושייאתא", "דחיטי", "ונישטרינהו", "בדובשא", "וניכול", "ונישתי", "אבתרייהו", "חמרא", "חייא"]

def words : List String := paragraph4 ++ paragraph5
abbrev freshKamka (days : Nat) : Bool := decide (days < 40)
abbrev objects (p : Person) (barley honey : Bool) : Bool := decide (p = «rav-aha-of-difti») && barley && !honey

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 19).take 3 = ["רב", "אחא", "מדיפתי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 8).take 5 = ["דלא", "עבר", "עילויה", "ארבעין", "יומין"]) ∧
    (freshKamka d = true ↔ d < 40) := by
  refine ⟨by decide, ?_⟩
  simp [freshKamka]

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 35).take 6 = ["ליתי", "תלת", "ברושייאתא", "דחיטי", "ונישטרינהו", "בדובשא"]) ∧
    (objects «rav-aha-of-difti» a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BarleyLoavesForThePalpitatingHeart
