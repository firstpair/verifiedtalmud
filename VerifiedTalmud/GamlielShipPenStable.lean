import VerifiedTalmud.Catalog
/-! 42b:16. A true flag marks the ship, a false flag the pen or stable. Compare the two rulings for the same enclosure. -/
namespace Talmud.GamlielShipPenStable
open Catalog

def words : List String := ["אמר", "רב", "הלכתא", "כרבן", "גמליאל", "בדיר", "וסהר", "וספינה", "ושמואל", "אמר", "הלכתא", "כרבן", "גמליאל", "בספינה", "אבל", "בדיר", "וסהר", "לא"]

abbrev ravRule (_ship : Bool) := true
abbrev shmuelRule (ship : Bool) := ship

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הלכתא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["ושמואל"]) else
  if p = «rabban-gamliel» then decide ((words.drop 4).take 1 = ["גמליאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 6 = ["הלכתא", "כרבן", "גמליאל", "בדיר", "וסהר", "וספינה"]) ∧
    (ravRule a = ravRule b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 10).take 8 = ["הלכתא", "כרבן", "גמליאל", "בספינה", "אבל", "בדיר", "וסהר", "לא"]) ∧
    (ravRule s ≠ shmuelRule s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GamlielShipPenStable
