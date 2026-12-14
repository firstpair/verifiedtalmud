import VerifiedTalmud.Catalog
/-! 21b:11–12. The flag says the blood is of creeping animals and the number counts olive-bulks. Rav Yehuda in the name of Rav sets the measure at one olive-bulk. “Not liable” is read as no karet, while the prohibition with flogging still applies. -/
namespace Talmud.BloodOfCreepingAnimals
open Catalog

def paragraph11 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "דם", "שרצים", "לוקין", "עליו", "בכזית", "מיתיבי", "דם", "הטחול", "דם", "הלב", "דם", "הכליות", "דם", "אברים", "הרי", "אלו", "בלא", "תעשה", "דם", "מהלכי", "שתים", "דם", "שרצים", "ורמשים", "אסור", "ואין", "חייבין", "עליו"]
def paragraph12 : List String := ["מאי", "אין", "חייבין", "עליו", "כרת", "אלאו", "מחייב"]

def words : List String := paragraph11 ++ paragraph12
abbrev flogged (creepingBlood : Bool) (olives : Nat) : Bool := creepingBlood && decide (1 ≤ olives)
abbrev karetForBlood (creepingBlood : Bool) (olives : Nat) : Bool := !creepingBlood && decide (1 ≤ olives)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "דם"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["דם", "שרצים", "לוקין", "עליו", "בכזית"]) ∧
    (flogged true 1 = true ∧ flogged true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 7 = ["מאי", "אין", "חייבין", "עליו", "כרת", "אלאו", "מחייב"]) ∧
    (karetForBlood true 1 = false ∧ flogged true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodOfCreepingAnimals
