import VerifiedTalmud.Catalog
/-! 21b:10–11. The first flag says there is plague among pigs, the second that their intestines resemble human ones. The fast rests on both, not on a general rule that a plague of one species spreads to all. The first flag says there is plague there, the second that no crossing between there and here would stop it. Both together justified the fast. -/
namespace Talmud.FastsForDistantPlagues
open Catalog

def paragraph10 : List String := ["אמרו", "ליה", "לרב", "יהודה", "איכא", "מותנא", "בחזירי", "גזר", "תעניתא", "נימא", "קסבר", "רב", "יהודה", "מכה", "משולחת", "ממין", "אחד", "משולחת", "מכל", "המינין", "לא", "שאני", "חזירי", "דדמיין", "מעייהו", "לבני", "אינשי"]
def paragraph11 : List String := ["אמרו", "ליה", "לשמואל", "איכא", "מותנא", "בי", "חוזאי", "גזר", "תעניתא", "א\"ל", "והא", "מרחק", "אמר", "ליכא", "מעברא", "הכא", "דפסיק", "ליה"]

def words : List String := paragraph10 ++ paragraph11
abbrev fastForPigs (pigPlague similarIntestines : Bool) := pigPlague && similarIntestines
abbrev fastForFarPlague (plague noCrossingStops : Bool) := plague && noCrossingStops

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמרו", "ליה", "לרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 27).take 3 = ["אמרו", "ליה", "לשמואל"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 6 = ["שאני", "חזירי", "דדמיין", "מעייהו", "לבני", "אינשי"]) ∧
    (fastForPigs p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 5 = ["ליכא", "מעברא", "הכא", "דפסיק", "ליה"]) ∧
    (fastForFarPlague p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.FastsForDistantPlagues
