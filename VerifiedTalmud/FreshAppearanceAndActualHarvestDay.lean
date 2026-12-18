import VerifiedTalmud.Catalog
/-! 24b:7–8. Rav and Levi at 24b:5 read permission as receipt and consumption respectively. Model permitted handling and consumption separately. Among fresh-looking fruits compare actual same-day picking with earlier picking and preservation. Hold all other restrictions absent. Same-day picking blocks both handling and eating here. -/
namespace Talmud.FreshAppearanceAndActualHarvestDay
open Catalog

def paragraph7 : List String := ["מיתיבי", "נכרי", "שהביא", "דורון", "לישראל", "אפילו", "דגים", "המפולמין", "ופירות", "בני", "יומן", "מותרין", "בשלמא", "למ\"ד", "מותרין", "לקבל", "שפיר", "אלא", "למאן", "דאמר", "מותרין", "באכילה", "פירות", "בני", "יומן", "מי", "שרו", "באכילה"]
def paragraph8 : List String := ["ולטעמיך", "פירות", "בני", "יומן", "מי", "שרו", "בטלטול", "אלא", "בכוורי", "דאדימי", "ופירי", "דכבישי", "בירקא", "עסקינן", "ואמאי", "קרי", "להו", "בני", "יומן", "שהן", "כעין", "בני", "יומן"]

def words : List String := paragraph7 ++ paragraph8
def context24bp5 : List String := ["ואמר", "מותרין", "הם:", "מותרין", "למאי", "רב", "אמר", "מותרין", "לקבל", "ולוי", "אמר", "מותרין", "באכילה"]
abbrev survives1995 (eating moved eaten : Bool) := if eating then eaten else moved
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context24bp5.drop 5).take 1 = ["רב"]) else
  if p = «levi-b-sisi» then decide ((context24bp5.drop 9).take 1 = ["ולוי"]) else
  false

theorem textualCase (m e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 12).take 10 = ["בשלמא", "למ\"ד", "מותרין", "לקבל", "שפיר", "אלא", "למאן", "דאמר", "מותרין", "באכילה"]) ∧
    ((survives1995 false m e && !survives1995 true m e) = true ↔ m = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 29).take 6 = ["פירות", "בני", "יומן", "מי", "שרו", "בטלטול"] ∧
     (words.drop 47).take 4 = ["שהן", "כעין", "בני", "יומן"]) ∧
    (survives1995 r (!p) (!p) = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.FreshAppearanceAndActualHarvestDay
