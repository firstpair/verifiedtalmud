import VerifiedTalmud.Catalog
/-! 54b:17. Rav and Shmuel both prohibit the ornamental use of the strap. Only restraint distinguishes their positions. A permissive answer within the two cases identifies Shmuel’s view and a strap used for restraint. Prohibition by itself does not identify the speaker. -/
namespace Talmud.StrapBetweenTheHorns
open Catalog

def words : List String := ["ולא", "ברצועה", "שבין", "קרניה:", "אי", "לרב", "(דאמר)", "בין", "לנוי", "בין", "לשמר", "אסור", "אי", "לשמואל", "(דאמר)", "לנוי", "אסור", "לשמר", "מותר:"]

def permitted (shmuel guarding : Bool) := shmuel && guarding

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["לשמואל"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 5 = ["בין", "לנוי", "בין", "לשמר", "אסור"] ∧
     (words.drop 15).take 4 = ["לנוי", "אסור", "לשמר", "מותר:"]) ∧
    (permitted true g ≠ permitted false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (s g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 7 = ["אי", "לשמואל", "(דאמר)", "לנוי", "אסור", "לשמר", "מותר:"]) ∧
    ((permitted s g = true ↔ s = true ∧ g = true) ∧ permitted s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.StrapBetweenTheHorns
