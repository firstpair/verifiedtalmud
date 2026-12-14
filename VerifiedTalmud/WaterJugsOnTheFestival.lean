import VerifiedTalmud.Catalog
/-! 148a:8. The second flag records that an alteration is possible. A small jug is taken to hold half of a large one, so the same water needs twice the walking. Changing to a larger jug would add to the load instead. -/
namespace Talmud.WaterJugsOnTheFestival
open Catalog

def words : List String := ["א\"ל", "רבא", "בר", "רב", "חנן", "לאביי", "מכדי", "אמרו", "רבנן", "כל", "מילי", "דיום", "טוב", "כמה", "דאפשר", "לשנויי", "משנינן", "הני", "נשי", "דמליין", "חצבייהו", "מיא", "מ\"ט", "לא", "משנין", "משום", "דלא", "אפשר", "היכי", "לעבדי", "דמליין", "בחצבא", "רבא", "לימלו", "בחצבא", "זוטא", "הא", "קא", "מפשו", "בהילוכא", "דמליין", "בחצבא", "זוטא", "לימלו", "בחצבא", "רבא", "קא", "מפשו", "במשוי"]

abbrev mustChange (festival possible : Bool) := festival && possible
abbrev trips (smallJug : Bool) (water : Nat) : Nat := if smallJug then 2 * water else water

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-chanan» then decide ((words.drop 1).take 4 = ["רבא", "בר", "רב", "חנן"]) else
  if p = «abaye» then decide ((words.drop 5).take 1 = ["לאביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["כמה", "דאפשר", "לשנויי", "משנינן"]) ∧
    (mustChange true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 3 = ["קא", "מפשו", "בהילוכא"]) ∧
    (trips true 2 = 4 ∧ trips false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterJugsOnTheFestival
