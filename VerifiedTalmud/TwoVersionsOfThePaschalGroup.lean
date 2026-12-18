import VerifiedTalmud.Catalog
/-! 88a:17–18. For the person half free, the baraita excludes both lambs. The inference from the mishna permits his own. Compare only his own lamb and his master’s. The edition associates alternating service with Beit Hillel’s earlier position and permission for his own group with the revision. The passage starts Beit Shammai’s reply. -/
namespace Talmud.TwoVersionsOfThePaschalGroup
open Catalog

def paragraph17 : List String := ["מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "לא", "יאכל", "משל", "רבו", "וכו':", "משל", "רבו", "הוא", "דלא", "יאכל", "אבל", "משל", "עצמו", "יאכל", "והא", "תניא", "לא", "יאכל", "לא", "משלו", "ולא", "משל", "רבו"]
def paragraph18 : List String := ["לא", "קשיא", "כאן", "כמשנה", "ראשונה", "כאן", "כמשנה", "אחרונה", "דתנן", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "בית", "הלל", "בית", "שמאי", "אומרים"]

def words : List String := paragraph17 ++ paragraph18
abbrev eats2084 (revised own : Bool) := revised && own

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 54).take 2 = ["בית", "הלל"]) else
  if p = «shammai» then decide ((words.drop 56).take 2 = ["בית", "שמאי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 11).take 9 = ["משל", "רבו", "הוא", "דלא", "יאכל", "אבל", "משל", "עצמו", "יאכל"] ∧
     (words.drop 24).take 5 = ["לא", "משלו", "ולא", "משל", "רבו"]) ∧
    (eats2084 true o ≠ eats2084 false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 31).take 6 = ["כאן", "כמשנה", "ראשונה", "כאן", "כמשנה", "אחרונה"] ∧
     (words.drop 53).take 6 = ["דברי", "בית", "הלל", "בית", "שמאי", "אומרים"]) ∧
    (eats2084 r true ≠ eats2084 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoVersionsOfThePaschalGroup
