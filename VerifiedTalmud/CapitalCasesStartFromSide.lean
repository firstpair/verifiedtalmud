import VerifiedTalmud.Catalog
/-! 36a:14–15. A true flag marks the greatest of the judges. Let m and d be the positions of the two acts in the verse. David is mentioned immediately after his men. -/
namespace Talmud.CapitalCasesStartFromSide
open Catalog

def paragraph14 : List String := ["דיני", "נפשות", "מתחילין", "מן", "הצד:", "מנא", "הני", "מילי", "אמר", "ר'", "אחא", "בר", "פפא", "אמר", "קרא", "(שמות", "כג,", "ב)", "לא", "תענה", "על", "ריב", "לא", "תענה", "על", "רב"]
def paragraph15 : List String := ["רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "מהכא", "(שמואל", "א", "כה,", "יג)", "ויאמר", "דוד", "לאנשיו", "חגרו", "איש", "[את]", "חרבו", "ויחגרו", "איש", "[את]", "חרבו", "ויחגור", "גם", "דוד", "את", "חרבו"]

def words : List String := paragraph14 ++ paragraph15
abbrev opens (greatest : Bool) := !greatest

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ahai-b-pappaios» then decide ((words.drop 10).take 3 = ["אחא", "בר", "פפא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 26).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 1 = ["יוחנן"]) else
  if p = «king-david» then decide ((words.drop 39).take 1 = ["דוד"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rebbi-ahai-b-pappaios» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 18).take 8 = ["לא", "תענה", "על", "ריב", "לא", "תענה", "על", "רב"]) ∧
    (opens g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m d : Nat) :
    (inPassage «rebbi-ahai-b-pappaios» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 45).take 2 = ["ויחגרו", "איש"] ∧
     (words.drop 49).take 5 = ["ויחגור", "גם", "דוד", "את", "חרבו"]) ∧
    (m + 1 = d → m < d ∧ ¬ d < m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CapitalCasesStartFromSide
