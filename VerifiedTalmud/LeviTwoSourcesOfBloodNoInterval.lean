import VerifiedTalmud.Catalog
/-! 36a:7–9. The first flag says the pure and impure blood come from two sources, the second that no interval separated her days of purity from the sighting. With two sources the new blood starts afresh. He explains the baraita where there was no interval, so retroactive impurity of a full day has nothing to apply to; with one source and an interval she would be impure retroactively. Levi is the Amora Levi (levi-b-sisi). -/
namespace Talmud.LeviTwoSourcesOfBloodNoInterval
open Catalog

def paragraph7 : List String := ["ת\"ש", "ושוין", "ברואה", "אחר", "דם", "טוהר", "שדיה", "שעתה"]
def paragraph8 : List String := ["בשלמא", "ללוי", "דאמר", "שני", "מעינות", "הן", "משום", "הכי", "דיה", "שעתה", "אלא", "לרב", "דאמר", "מעין", "אחד", "הוא", "אמאי", "דיה", "שעתה", "תטמא", "מעת", "לעת"]
def paragraph9 : List String := ["דליכא", "שהות"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev impureOnlyFromSighting (twoSources noInterval : Bool) : Bool := twoSources || noInterval

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 8).take 3 = ["בשלמא", "ללוי", "דאמר"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["אלא", "לרב", "דאמר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 6 = ["בשלמא", "ללוי", "דאמר", "שני", "מעינות", "הן"]) ∧
    (impureOnlyFromSighting true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (x : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 2 = ["דליכא", "שהות"]) ∧
    (impureOnlyFromSighting false true = true ∧ impureOnlyFromSighting false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.LeviTwoSourcesOfBloodNoInterval
