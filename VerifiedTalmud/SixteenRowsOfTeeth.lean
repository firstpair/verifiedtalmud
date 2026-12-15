import VerifiedTalmud.Catalog
/-! 60b:10. They ruined their place, they desired many gods, and all who saw them were seized with convulsions; each reason counts once. Rav Yosef says each had sixteen rows of teeth. -/
namespace Talmud.SixteenRowsOfTeeth
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "עוים", "מתימן", "באו", "ולמה", "נקרא", "שמן", "עוים", "שעיותו", "את", "מקומן", "ד\"א", "עוים", "שאיוו", "לאלהות", "הרבה", "ד\"א", "עוים", "שכל", "הרואה", "אותם", "אוחזתו", "עוית", "א\"ר", "יוסף", "ואית", "להו", "שיתסרי", "דרי", "שיני", "לכל", "חד", "וחד"]

abbrev reasons (a b c : Nat) : Nat := a + b + c
abbrev rowsEach : Nat := 16
abbrev teller : Person := «rav-yosef-b-chiyya»

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 26).take 1 = ["יוסף"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 6).take 4 = ["ולמה", "נקרא", "שמן", "עוים"]) ∧
    (a = 1 → b = 1 → c = 1 → reasons a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold reasons
  omega

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 27).take 5 = ["ואית", "להו", "שיתסרי", "דרי", "שיני"]) ∧
    (teller = «rav-yosef-b-chiyya» ∧ rowsEach = 16) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixteenRowsOfTeeth
