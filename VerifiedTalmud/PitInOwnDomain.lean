import VerifiedTalmud.Catalog
/-! 21a:18–19. The flag marks the view that a pit in one’s own domain carries no liability. The reply for Rav opens by saying his ruling can stand either way. The two records coincide only on Shmuel’s premise. -/
namespace Talmud.PitInOwnDomain
open Catalog

def paragraph18 : List String := ["ושמואל", "דאמר", "חייב", "קסבר", "בור", "ברשותו", "פטור"]
def paragraph19 : List String := ["אמר", "לך", "רב", "לעולם", "אימא", "לך"]

def words : List String := paragraph18 ++ paragraph19
abbrev shmuelLiable (ownPitExempt : Bool) := ownPitExempt
abbrev ravExempt (_ownPitExempt : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "לך", "רב"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["ושמואל", "דאמר", "חייב", "קסבר", "בור", "ברשותו", "פטור"]) ∧
    (shmuelLiable x = true ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 3 = ["לעולם", "אימא", "לך"]) ∧
    (shmuelLiable x = ravExempt x ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PitInOwnDomain
