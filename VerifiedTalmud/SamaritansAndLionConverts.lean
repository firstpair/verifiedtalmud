import VerifiedTalmud.Catalog
/-! 3b:16–17. The flags record whether the outsider touched in the case cited and in the case at hand. There he did not touch and here he did, so the cases differ. The flags record whether the Samaritans converted for fear of lions and whether their conversion was genuine. Rav Ashi holds they are lion converts, so they lack Jewish status whatever else holds. -/
namespace Talmud.SamaritansAndLionConverts
open Catalog

def paragraph16 : List String := ["רבא", "לא", "אמר", "כאביי", "כי", "קושייה", "אביי", "לא", "אמר", "כרבא", "התם", "לא", "נגע", "הכא", "נגע"]
def paragraph17 : List String := ["רב", "אשי", "לא", "אמר", "כתרוייהו", "קסבר", "כותים", "גרי", "אריות", "הן"]

def words : List String := paragraph16 ++ paragraph17
abbrev comparable (touchedThere touchedHere : Bool) := touchedThere == touchedHere
abbrev jewishStatus (lionConvert trueConvert : Bool) := trueConvert && !lionConvert

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "לא", "אמר"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["כאביי"]) else
  if p = «rav-ashi» then decide ((words.drop 15).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["התם", "לא", "נגע", "הכא", "נגע"]) ∧
    (comparable t t = true ∧ comparable false true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 5 = ["קסבר", "כותים", "גרי", "אריות", "הן"]) ∧
    (jewishStatus true c = false ∧ (jewishStatus l c = true ↔ c = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.SamaritansAndLionConverts
