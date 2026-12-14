import VerifiedTalmud.Catalog
/-! 37b:10. The flags mark that Rav had died and that his students were present. Shmuel asked them in that case. The flags mark that they answered and that they cited Rav. The report is Rav’s ruling only with both. -/
namespace Talmud.ShmuelAsksRavsStudents
open Catalog

def words : List String := ["אשכחינהו", "שמואל", "לתלמידי", "דרב", "אמר", "להו", "מאי", "אמר", "רב", "במסוכנת", "אמרו", "ליה", "הכי", "אמר", "רב"]

abbrev asksStudents (ravDied studentsPresent : Bool) : Bool := ravDied && studentsPresent
abbrev reportedRuling (answer inRavsName : Bool) : Bool := answer && inRavsName

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אשכחינהו", "שמואל"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase (d p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 4 = ["מאי", "אמר", "רב", "במסוכנת"]) ∧
    (asksStudents d p = true ↔ d = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem consequence (a r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["אמרו", "ליה", "הכי", "אמר", "רב"]) ∧
    (reportedRuling a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.ShmuelAsksRavsStudents
