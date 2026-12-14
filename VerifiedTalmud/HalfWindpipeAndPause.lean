import VerifiedTalmud.Catalog
/-! 28a:10–11. Half a windpipe is not yet an act of slaughter, so the pause is disregarded. The flags mark cutting the gullet and the jugular veins. -/
namespace Talmud.HalfWindpipeAndPause
open Catalog

def paragraph10 : List String := ["ת\"ש", "שחט", "שני", "חצאי", "סימנין", "בעוף", "פסולה", "ואין", "צריך", "לומר", "בבהמה", "ר'", "יהודה", "אומר", "בעוף", "עד", "שישחוט", "את", "הושט", "ואת", "הורידין", "משום", "דושט", "סמוך", "לורידין"]
def paragraph11 : List String := ["ת\"ש", "שחט", "חצי", "גרגרת", "ושהה", "כדי", "שחיטה", "אחרת", "וגמר", "שחיטתו", "כשרה", "מאי", "לאו", "בעוף", "ומאי", "גמרה", "גמרה", "לגרגרת", "לא", "בבהמה", "ומאי", "גמרה", "גמרה", "לשחיטה", "כולה"]

def words : List String := paragraph10 ++ paragraph11
abbrev valid (pausedAfterHalfWindpipe : Bool) := true || pausedAfterHalfWindpipe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 10 = ["שחט", "חצי", "גרגרת", "ושהה", "כדי", "שחיטה", "אחרת", "וגמר", "שחיטתו", "כשרה"]) ∧
    (valid p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (gullet veins : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["בעוף", "עד", "שישחוט", "את", "הושט", "ואת", "הורידין"]) ∧
    ((gullet && veins) = true ↔ gullet = true ∧ veins = true) := by
  refine ⟨by decide, ?_⟩
  cases gullet <;> cases veins <;> decide

end Talmud.HalfWindpipeAndPause
