import VerifiedTalmud.Catalog
/-! 110b:9–11. Rav Zeira moves from return of the original item to animal tithe. Assume all conditions of the undivided inheritance analogy in the heir branch. The gift analogy exempts the animals. Keep the classification of these priests open. -/
namespace Talmud.ZeirasTenAnimalsAndTheUnresolvedClassification
open Catalog

def paragraph9 : List String := ["רב", "זעירא", "בעי", "הכי", "אפילו", "אם", "תימצי", "לומר", "מקבלי", "מתנה", "הוו", "הא", "לא", "איבעיא", "לן", "דההיא", "מתנה", "אמר", "רחמנא", "דניתיב", "להו"]
def paragraph10 : List String := ["אלא", "כי", "קמבעיא", "לן", "כגון", "שנפלו", "לו", "עשר", "בהמות", "בגזל", "הגר", "מחייבי", "לאפרושי", "מינייהו", "מעשר", "או", "לא"]
def paragraph11 : List String := ["יורשין", "הוו", "דאמר", "מר", "קנו", "בתפיסת", "הבית", "חייבין", "או", "דלמא", "מקבלי", "מתנות", "הוו", "ותנן", "הלוקח", "והניתן", "לו", "במתנה", "פטור", "ממעשר", "בהמה", "מאי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Status where | heir | recipient deriving DecidableEq
abbrev due (s : Status) (animals : Nat) := s = .heir ∧ 10 ≤ animals

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רב", "זעירא"]) else
  false

theorem textualCase (s : Status) :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 7 = ["אפילו", "אם", "תימצי", "לומר", "מקבלי", "מתנה", "הוו"] ∧
     (words.drop 21).take 9 = ["אלא", "כי", "קמבעיא", "לן", "כגון", "שנפלו", "לו", "עשר", "בהמות"]) ∧
    (due s 10 ↔ s = .heir) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 38).take 2 = ["יורשין", "הוו"] ∧
     (words.drop 46).take 5 = ["או", "דלמא", "מקבלי", "מתנות", "הוו"] ∧
     (words.drop 56).take 4 = ["פטור", "ממעשר", "בהמה", "מאי"]) ∧
    (due .heir 10 ∧ ¬ due .recipient 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZeirasTenAnimalsAndTheUnresolvedClassification
