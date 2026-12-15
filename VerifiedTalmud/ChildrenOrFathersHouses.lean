import VerifiedTalmud.Catalog
/-! 118b:13. Then there were six; counting children there would be many, not six. If it counted children the portions would be many; six fathers’ houses do not fit any other number. -/
namespace Talmud.ChildrenOrFathersHouses
open Catalog

def words : List String := ["וא\"ל", "רב", "פפא", "לאביי", "קרא", "מאי", "קא", "חשיב", "אי", "טפלים", "קא", "חשיב", "טובא", "הוו", "אי", "בתי", "אבות", "קחשיב", "שיתא", "הוו"]

abbrev portions (countsChildren : Bool) (houses : Nat) : Bool := !countsChildren && decide (houses = 6)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 6 = ["אי", "בתי", "אבות", "קחשיב", "שיתא", "הוו"]) ∧
    (portions false 6 = true ∧ portions true 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 6 = ["אי", "טפלים", "קא", "חשיב", "טובא", "הוו"]) ∧
    (h ≠ 6 → portions false h = false) := by
  refine ⟨by decide, ?_⟩
  intro hh
  simp [portions, hh]

end Talmud.ChildrenOrFathersHouses
