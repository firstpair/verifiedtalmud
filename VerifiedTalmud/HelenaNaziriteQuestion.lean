import VerifiedTalmud.Catalog
/-! 20a:1–2. Fine at the start. Asked. -/
namespace Talmud.HelenaNaziriteQuestion
open Catalog

def paragraph1 : List String := ["ובית", "הלל", "סברי", "משום", "אוירא", "גזרו", "עליה", "לא", "דכולי", "עלמא", "משום", "גושה", "גזרו", "עליה", "וב\"ש", "סברי", "בסתם", "נזירות", "קניסנא", "וב\"ה", "סברי", "כי", "קניסנא", "בתחילת", "נזירות:"]
def paragraph2 : List String := ["מעשה", "בהילני", "המלכה", "וכו':", "איבעיא", "להו", "בשנטמאת", "ואליבא", "דב\"ש", "או", "דלמא", "בשלא", "נטמאת", "ואליבא", "דב\"ה"]

def words : List String := paragraph1 ++ paragraph2
abbrev asked4060 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «queen-helena» then decide ((words.drop 26).take 2 = ["בהילני", "המלכה"]) else
  false

theorem textualCase  :
    (inPassage «queen-helena» = true ∧
     (words.drop 19).take 6 = ["וב\"ה", "סברי", "כי", "קניסנא", "בתחילת", "נזירות:"]) ∧
    (asked4060 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «queen-helena» = true ∧
     (words.drop 25).take 6 = ["מעשה", "בהילני", "המלכה", "וכו':", "איבעיא", "להו"]) ∧
    (asked4060 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HelenaNaziriteQuestion
