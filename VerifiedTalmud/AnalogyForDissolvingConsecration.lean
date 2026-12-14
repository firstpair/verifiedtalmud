import VerifiedTalmud.Catalog
/-! 78a:4–5. The first flag marks use of the verbal analogy, the second the view of Beit Shammai, who hold that consecration cannot be dissolved. Rav Sheshet derives from the analogy that a halakhic authority may dissolve consecration. Beit Shammai do not accept the verbal analogy, and they hold that consecration cannot be dissolved, so on their view the verse “the heads of the tribes” teaches nothing about consecration. -/
namespace Talmud.AnalogyForDissolvingConsecration
open Catalog

def paragraph4 : List String := ["ראשי", "המטות", "בשחוטי", "חוץ", "למאי", "הלכתא", "אמר", "רב", "ששת", "לומר", "שיש", "שאלה", "בהקדש"]
def paragraph5 : List String := ["לב\"ש", "דאמר", "אין", "שאלה", "בהקדש", "ראשי", "המטות", "דכתיב", "בשחוטי", "חוץ", "למאי", "הלכתא", "ב\"ש", "לית", "להו", "גזירה", "שוה"]

def words : List String := paragraph4 ++ paragraph5
abbrev canDissolveConsecration (usesAnalogy beitShammai : Bool) : Bool := usesAnalogy && !beitShammai

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 7).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 4 = ["לומר", "שיש", "שאלה", "בהקדש"]) ∧
    (canDissolveConsecration true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 4 = ["לית", "להו", "גזירה", "שוה"]) ∧
    (canDissolveConsecration u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AnalogyForDissolvingConsecration
