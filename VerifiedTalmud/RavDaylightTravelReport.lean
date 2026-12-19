import VerifiedTalmud.Catalog
/-! 60a:19. Rav Yehuda cites Rav. The continuation at 60b:1 recommends daylight for both arrival and departure. The same expression for good light governs both verbs. -/
namespace Talmud.RavDaylightTravelReport
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב"]

def context60bp1 : List String := ["לעולם", "יכנס", "אדם", "בכי", "טוב", "ויצא", "בכי", "טוב", "שנאמר", "(שמות", "יב,", "כב)", "ואתם", "לא", "תצאו", "איש", "מפתח", "ביתו", "עד", "בקר"]
inductive Direction where
  | arrive | depart
  deriving DecidableEq
def preferred (_ : Direction) (daylight : Bool) := daylight

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) ∧
    ((context60bp1.drop 0).take 8 = ["לעולם", "יכנס", "אדם", "בכי", "טוב", "ויצא", "בכי", "טוב"] ∧ (preferred .arrive true = true ∧ preferred .depart true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (day : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "רב"]) ∧
    ((context60bp1.drop 0).take 8 = ["לעולם", "יכנס", "אדם", "בכי", "טוב", "ויצא", "בכי", "טוב"] ∧ (preferred .arrive day = preferred .depart day)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases day <;> decide

end Talmud.RavDaylightTravelReport
