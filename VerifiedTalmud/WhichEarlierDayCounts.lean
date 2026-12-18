import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47a:6–7. The first answer compares the opening night with daytime. Encode obligation by true. The last day differs from the opening night alone among these two comparisons. Ravina compares the preceding day. Fix a difference from the earlier observance and test exactly when the comparison fails to extend to yesterday. -/
namespace Talmud.WhichEarlierDayCounts
open Catalog

def paragraph6 : List String := ["אי", "הכי", "שביעי", "של", "פסח", "נמי", "הרי", "חלוק", "באכילת", "מצה", "דאמר", "מר", "לילה", "ראשונה", "חובה", "מכאן", "ואילך", "רשות", "הכי", "השתא", "התם", "מלילה", "חלוק", "מיום", "אינו", "חלוק", "הכא", "אפילו", "מיום", "נמי", "חלוק"]
def paragraph7 : List String := ["רבינא", "אמר", "זה", "חלוק", "משלפניו", "וזה", "חלוק", "משלפני", "פניו"]

def words : List String := paragraph6 ++ paragraph7
abbrev change2094 (earlier last today : Bool) := earlier ≠ today ∧ last = today

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 31).take 1 = ["רבינא"]) else
  false

theorem textualCase (n d : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 12).take 6 = ["לילה", "ראשונה", "חובה", "מכאן", "ואילך", "רשות"] ∧
     (words.drop 20).take 6 = ["התם", "מלילה", "חלוק", "מיום", "אינו", "חלוק"]) ∧
    (change2094 n d false ↔ n = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> decide

theorem consequence (a y t : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     (words.drop 31).take 9 = ["רבינא", "אמר", "זה", "חלוק", "משלפניו", "וזה", "חלוק", "משלפני", "פניו"]) ∧
    (a ≠ t → (¬ change2094 a y t ↔ y ≠ t)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases y <;> cases t <;> decide

end Talmud.WhichEarlierDayCounts
