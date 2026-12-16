import VerifiedTalmud.Catalog
/-! 16a:23. The predicate describes the scope of this particular decree of Rabbi Yehuda HaNasi. The thigh is concealed. A private lesson outside the market falls outside this decree. -/
namespace Talmud.TeachingStudentsInTheMarket
open Catalog

def words : List String := ["שוב", "פעם", "אחד", "גזר", "רבי", "שלא", "ישנו", "לתלמידים", "בשוק", "מאי", "דרש", "(שיר", "השירים", "ז,", "ב)", "חמוקי", "ירכיך", "כמו", "חלאים", "מה", "ירך", "בסתר"]

abbrev market172 (students market : Bool) := students && market

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["רבי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 6 = ["גזר", "רבי", "שלא", "ישנו", "לתלמידים", "בשוק"]) ∧
    (market172 true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 7 = ["חמוקי", "ירכיך", "כמו", "חלאים", "מה", "ירך", "בסתר"]) ∧
    (market172 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeachingStudentsInTheMarket
