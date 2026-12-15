import VerifiedTalmud.Catalog
/-! 76b:1–2. For the two contrasting examples take the presence of a fatty piece as the premise of the first explanation. Restrict the comparison to the reported co-roasting without direct contact. -/
namespace Talmud.TheTwoRoastsAndLevisAromaArgument
open Catalog

def paragraph1 : List String := ["בשר", "שחוטה", "שמן", "שצלאו", "עם", "בשר", "נבילה", "כחוש", "אסור", "מאי", "טעמא", "מפטמי", "מהדדי"]
def paragraph2 : List String := ["ולוי", "אמר", "אפילו", "בשר", "שחוטה", "כחוש", "שצלאו", "עם", "בשר", "נבילה", "שמן", "מותר", "מאי", "טעמא", "ריחא", "בעלמא", "הוא", "וריחא", "לאו", "מילתא", "היא", "עביד", "לוי", "עובדא", "בי", "ריש", "גלותא", "בגדי", "ודבר", "אחר"]

def words : List String := paragraph1 ++ paragraph2
abbrev exchange63 (fatA fatB : Bool) := fatA || fatB
abbrev forbids63 (aromaCounts contact : Bool) := aromaCounts || contact

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 13).take 1 = ["ולוי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 9 = ["בשר", "שחוטה", "שמן", "שצלאו", "עם", "בשר", "נבילה", "כחוש", "אסור"] ∧
     (words.drop 11).take 2 = ["מפטמי", "מהדדי"]) ∧
    (exchange63 b (!b) = true ∧ exchange63 (!b) b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 13).take 12 = ["ולוי", "אמר", "אפילו", "בשר", "שחוטה", "כחוש", "שצלאו", "עם", "בשר", "נבילה", "שמן", "מותר"] ∧
     (words.drop 27).take 7 = ["ריחא", "בעלמא", "הוא", "וריחא", "לאו", "מילתא", "היא"]) ∧
    (forbids63 true false ≠ forbids63 false false ∧ forbids63 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoRoastsAndLevisAromaArgument
