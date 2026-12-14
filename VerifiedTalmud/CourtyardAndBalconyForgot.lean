import VerifiedTalmud.Catalog
/-! 59b:15. The flags record whether each of his two statements permits; they conflict when they differ, which is the Gemara’s challenge. Residents of the courtyard and of the balcony who forgot to join in an eiruv are two groups, and two groups without an eiruv restrict each other. -/
namespace Talmud.CourtyardAndBalconyForgot
open Catalog

def words : List String := ["ומי", "אמר", "רב", "נחמן", "הכי", "והאמר", "רב", "נחמן", "אמר", "שמואל", "אנשי", "חצר", "ואנשי", "מרפסת", "ששכחו"]

abbrev contradicts (saidHere saidThere : Bool) : Bool := saidHere != saidThere
abbrev restrict (groupsWithoutEruv : Nat) : Bool := decide (2 ≤ groupsWithoutEruv)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["ומי", "אמר", "רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 4 = ["נחמן", "אמר", "שמואל", "אנשי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["ומי", "אמר", "רב", "נחמן", "הכי"]) ∧
    (contradicts true false = true ∧ (contradicts a b = false ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 5 = ["אנשי", "חצר", "ואנשי", "מרפסת", "ששכחו"]) ∧
    (restrict 2 = true ∧ restrict 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtyardAndBalconyForgot
