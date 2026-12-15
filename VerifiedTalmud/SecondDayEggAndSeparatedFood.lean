import VerifiedTalmud.Catalog
/-! 3a:9–13. Compare the first day result under the two reports, assuming the egg and liquid share one rationale. Hold the egg report fixed to illustrate the effect of reversing the other attribution. The shared rationale is the premise of comparison. -/
namespace Talmud.SecondDayEggAndSeparatedFood
open Catalog

def paragraph9 : List String := ["אלמא", "כל", "אוכלין", "לרבי", "יהודה", "אוכלא", "דאפרת", "הוא"]
def paragraph10 : List String := ["ורמינהו", "ועוד", "אמר", "רבי", "יהודה", "מתנה", "אדם", "על", "כלכלה", "של", "פירות", "ביום", "טוב", "ראשון"]
def paragraph11 : List String := ["ואוכלה", "בשני", "וכן", "ביצה", "שנולדה", "בראשון", "תאכל", "בשני"]
def paragraph12 : List String := ["בשני", "אין", "בראשון", "לא", "ומשני", "רבי", "יוחנן", "מוחלפת", "השיטה"]
def paragraph13 : List String := ["ומדקא", "מרמי", "להו", "אהדדי", "שמע", "מינה", "חד", "טעמא", "הוא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev eggAllowed (second : Bool) := second
abbrev consistent (separatedAllowed : Bool) := separatedAllowed == eggAllowed false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["לרבי", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["אלמא", "כל", "אוכלין", "לרבי", "יהודה", "אוכלא", "דאפרת", "הוא"] ∧
     (words.drop 24).take 6 = ["וכן", "ביצה", "שנולדה", "בראשון", "תאכל", "בשני"] ∧
     (words.drop 30).take 4 = ["בשני", "אין", "בראשון", "לא"]) ∧
    (eggAllowed true = true ∧ consistent true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 5 = ["ומשני", "רבי", "יוחנן", "מוחלפת", "השיטה"] ∧
     (words.drop 43).take 5 = ["שמע", "מינה", "חד", "טעמא", "הוא"]) ∧
    (consistent s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondDayEggAndSeparatedFood
