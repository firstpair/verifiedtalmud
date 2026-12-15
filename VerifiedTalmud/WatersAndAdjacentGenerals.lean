import VerifiedTalmud.Catalog
/-! 66b:9–12. Restrict natural waters to the named seas and rivers. The vessel case is the one described here. Check the two occurrences at the start of the proposed reading and reply. Their adjacency in the verse motivates the next question, which continues beyond this page. -/
namespace Talmud.WatersAndAdjacentGenerals
open Catalog

def paragraph9 : List String := ["אימא", "בכלים", "אע\"ג", "דאית", "ליה", "לא", "תיכול", "לא", "סלקא", "דעתך", "דכתיב", "(ויקרא", "יא,", "י)", "וכל", "אשר", "אין", "לו", "סנפיר", "וקשקשת", "בימים", "ובנחלים", "מכל", "שרץ", "המים", "בימים", "ובנחלים", "דלית", "ליה", "לא", "תיכול", "הא", "בכלים", "אע\"ג", "דלית", "ליה", "אכול"]
def paragraph10 : List String := ["ואימא", "במים", "כלל", "בימים", "ובנחלים", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "ימים", "ונחלים", "אין", "נעיצין", "וחריצין", "לא"]
def paragraph11 : List String := ["במים", "חזר", "וכלל"]
def paragraph12 : List String := ["הני", "תרי", "כללי", "דסמיכי", "להדדי", "נינהו", "אמר", "רבינא", "כדאמרי", "במערבא", "כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכין", "זה", "לזה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev prohibited (natural signs : Bool) := natural && !signs
abbrev counted (repeatWater : Bool) : Nat := if repeatWater then 2 else 1

theorem textualCase (s : Bool) :
    ((words.drop 25).take 12 = ["בימים", "ובנחלים", "דלית", "ליה", "לא", "תיכול", "הא", "בכלים", "אע\"ג", "דלית", "ליה", "אכול"]) ∧
    (prohibited true s ≠ prohibited false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 38).take 5 = ["במים", "כלל", "בימים", "ובנחלים", "פרט"] ∧
     (words.drop 56).take 3 = ["במים", "חזר", "וכלל"] ∧
     (words.drop 59).take 6 = ["הני", "תרי", "כללי", "דסמיכי", "להדדי", "נינהו"]) ∧
    (paragraph10[1]? = paragraph11.head? ∧ counted true = counted false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WatersAndAdjacentGenerals
