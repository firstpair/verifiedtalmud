import VerifiedTalmud.Catalog
/-! 27b:14–16. The flags mark that the creature is a bird and that only Torah law is considered. Rav Yehuda, citing Rabbi Yitzḥak ben Pineḥas (no catalog entry; left unnamed), says a bird needs no slaughter by Torah law, since “he shall spill” suffices. The wild animal is juxtaposed to disqualified consecrated animals, which need slaughter, and the phrase is applied to the bird, which follows it. So the wild animal still needs slaughter. -/
namespace Talmud.SlaughterOfBirdsNotFromTheTorah
open Catalog

def paragraph14 : List String := ["אמר", "רב", "יהודה", "משום", "ר'", "יצחק", "בן", "פנחס", "אין", "שחיטה", "לעוף", "מן", "התורה", "שנאמר", "ושפך", "בשפיכה", "בעלמא", "סגי"]
def paragraph15 : List String := ["א\"ה", "חיה", "נמי", "איתקש", "לפסולי", "המוקדשין", "עוף", "נמי", "איתקש", "לבהמה", "דכתיב", "זאת", "תורת", "הבהמה", "והעוף", "הא", "כתיב", "(ויקרא", "יז,", "יג)", "ושפך", "את", "דמו"]
def paragraph16 : List String := ["ומאי", "חזית", "דשדייה", "ליה", "על", "עוף", "שדייה", "אחיה", "מסתברא", "משום", "דסליק", "מיניה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mustSlaughter (bird biblicalOnly : Bool) : Bool := !(bird && biblicalOnly)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 5 = ["אין", "שחיטה", "לעוף", "מן", "התורה"]) ∧
    (mustSlaughter true true = false ∧ mustSlaughter false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 41).take 6 = ["ומאי", "חזית", "דשדייה", "ליה", "על", "עוף"]) ∧
    (mustSlaughter false b = true ∧ mustSlaughter true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SlaughterOfBirdsNotFromTheTorah
