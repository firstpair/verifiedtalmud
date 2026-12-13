import VerifiedTalmud.Catalog
/-! 102a:17. Model hanging a lowered curtain and removing a hanging one as the two directions of a state change. Rav reports both as permitted in Rabbi Ḥiyya’s name. With the two curtain positions as states, one operation takes the curtain to the target exactly when the positions differ. -/
namespace Talmud.CurtainInverseActions
open Catalog

def words : List String := ["אמר", "רב", "משום", "רבי", "חייא", "וילון", "מותר", "לנטותו", "ומותר", "לפורקו", "בשבת"]

def moveCurtain (hanging : Bool) := !hanging

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 3).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (start : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 5).take 6 = ["וילון", "מותר", "לנטותו", "ומותר", "לפורקו", "בשבת"]) ∧
    (moveCurtain (moveCurtain start) = start) := by
  refine ⟨by decide, ?_⟩
  cases start <;> decide

theorem consequence (start target : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 2 = ["מותר", "לנטותו"] ∧
     (words.drop 8).take 2 = ["ומותר", "לפורקו"]) ∧
    (moveCurtain start = target ↔ start ≠ target) := by
  refine ⟨by decide, ?_⟩
  cases start <;> cases target <;> decide

end Talmud.CurtainInverseActions
