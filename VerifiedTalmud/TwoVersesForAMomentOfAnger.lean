import VerifiedTalmud.Catalog
/-! 7a:15. The second field gives the duration of anger in the homiletic reading. The instruction to hide briefly supplies the same unit without quantifying its length. -/
namespace Talmud.TwoVersesForAMomentOfAnger
open Catalog

def words : List String := ["ומנא", "לן", "דרגע", "רתח", "שנא'", "(תהלים", "ל,", "ו)", "כי", "רגע", "באפו", "חיים", "ברצונו", "ואב\"א", "מהכא", "(ישעיהו", "כו,", "כ)", "חבי", "כמעט", "רגע", "עד", "יעבור", "זעם"]

abbrev evidence392 (isaiah : Bool) := if isaiah then ("hide","moment") else ("favor","moment")

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 15).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     (words.drop 8).take 5 = ["כי", "רגע", "באפו", "חיים", "ברצונו"]) ∧
    (evidence392 false = ("favor","moment")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 18).take 6 = ["חבי", "כמעט", "רגע", "עד", "יעבור", "זעם"]) ∧
    ((evidence392 i).2 = "moment") := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoVersesForAMomentOfAnger
