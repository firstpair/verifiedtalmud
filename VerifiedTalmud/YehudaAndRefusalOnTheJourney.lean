import VerifiedTalmud.Catalog
/-! 108a:2. The two forms of refusal differ in their objects. Adding the second declaration changes the result only where the first was absent. For the direct refusal of the husband, Rabbi Yehuda’s traveling example and the ordinary case agree regardless of any further words about betrothal. The traveling example addresses only the direct form. -/
namespace Talmud.YehudaAndRefusalOnTheJourney
open Catalog

def words : List String := ["תנו", "רבנן", "אי", "זהו", "מיאון", "אמרה", "אי", "אפשי", "בפלוני", "בעלי", "אי", "אפשי", "בקידושין", "שקידשוני", "אמי", "ואחי", "יתר", "על", "כן", "אמר", "ר'", "יהודה", "אפילו", "יושבת", "באפריון", "והולכת", "מבית", "אביה", "לבית", "בעלה", "ואמרה", "אי", "אפשי", "בפלוני", "בעלי", "זהו", "מיאון"]

def recognized (spouse betrothal : Bool) := spouse || betrothal
def moving (journey spouse betrothal : Bool) := if journey then spouse else recognized spouse betrothal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["אי", "אפשי", "בפלוני", "בעלי"] ∧
     (words.drop 10).take 6 = ["אי", "אפשי", "בקידושין", "שקידשוני", "אמי", "ואחי"]) ∧
    (recognized s b ≠ s ↔ s = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (j b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 3 = ["אפילו", "יושבת", "באפריון"] ∧
     (words.drop 30).take 7 = ["ואמרה", "אי", "אפשי", "בפלוני", "בעלי", "זהו", "מיאון"]) ∧
    (moving j true b = recognized true b ∧ moving j true b = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases b <;> decide

end Talmud.YehudaAndRefusalOnTheJourney
