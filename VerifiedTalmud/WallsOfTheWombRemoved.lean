import VerifiedTalmud.Catalog
/-! 70a:19. The first flag marks walls of the womb in their place, the second the lenient side of the dilemma, that walls out of place also sanctify. In their place they certainly sanctify the firstborn. Out of place, one side says they do not sanctify, the other that they do; the model gives each answer as the second input. -/
namespace Talmud.WallsOfTheWombRemoved
open Catalog

def words : List String := ["בעי", "מר", "בר", "רב", "אשי", "נעקרו", "כותלי", "בית", "הרחם", "מהו", "נעקרו", "ליתנהו", "אלא", "נעקרו", "ותלו", "ליה", "בצואריה", "מאי", "במקומן", "מקדשי", "שלא", "במקומן", "לא", "מקדשי", "או", "דלמא", "שלא", "במקומן", "נמי", "מקדשי"]

abbrev wallsSanctify (inPlace detachedCount : Bool) : Bool := inPlace || detachedCount

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 5 = ["בעי", "מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 18).take 2 = ["במקומן", "מקדשי"]) ∧
    (wallsSanctify true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 20).take 10 = ["שלא", "במקומן", "לא", "מקדשי", "או", "דלמא", "שלא", "במקומן", "נמי", "מקדשי"]) ∧
    (wallsSanctify false false = false ∧ wallsSanctify false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WallsOfTheWombRemoved
