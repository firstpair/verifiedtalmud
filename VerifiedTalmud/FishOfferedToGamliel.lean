import VerifiedTalmud.Catalog
/-! 24a:19. Rabban Gamliel permits the doubtful case but declines the fish. If acceptance requires permission, refusal by itself would fit either ruling. The expressed permission and the refusal together disprove the converse that permission entails acceptance. -/
namespace Talmud.FishOfferedToGamliel
open Catalog

def words : List String := ["גמ׳", "מעשה", "לסתור", "חסורי", "מחסרא", "והכי", "קתני", "ספק", "מוכן", "אסור", "ורבן", "גמליאל", "מתיר", "ומעשה", "נמי", "בנכרי", "אחד", "שהביא", "דגים", "לרבן", "גמליאל", "ואמר", "מותרין", "הן", "אלא", "שאין", "רצוני", "לקבל", "הימנו"]

def compatible (permitted accepts : Bool) := !accepts || permitted

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 10).take 2 = ["ורבן", "גמליאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 7).take 6 = ["ספק", "מוכן", "אסור", "ורבן", "גמליאל", "מתיר"] ∧
     (words.drop 22).take 7 = ["מותרין", "הן", "אלא", "שאין", "רצוני", "לקבל", "הימנו"]) ∧
    (compatible p false = true ∧ compatible p true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 22).take 7 = ["מותרין", "הן", "אלא", "שאין", "רצוני", "לקבל", "הימנו"]) ∧
    (compatible true false = true ∧ compatible false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FishOfferedToGamliel
