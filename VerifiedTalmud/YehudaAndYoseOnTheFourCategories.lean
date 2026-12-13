import VerifiedTalmud.Catalog
/-! 39b:7. Number the four terms as they appear in Yose’s division. Compare only whether the second anatomical site is included. Yose includes half of the four, between the all and none readings. One example from each pair suffices to distinguish all three readings. Taking both examples from the first pair would instead merge the first and third readings. -/
namespace Talmud.YehudaAndYoseOnTheFourCategories
open Catalog

def words : List String := ["בביצים", "ולא", "בגיד", "אימא", "אף", "בביצים", "דברי", "רבי", "יהודה", "רבי", "אליעזר", "בן", "יעקב", "אומר", "כולן", "בגיד", "רבי", "יוסי", "אומר", "מעוך", "וכתות", "אף", "בביצים", "נתוק", "וכרות", "בגיד", "אין", "בביצים", "לא"]

def includesSecond (opinion item : Nat) := decide (opinion = 0 ∨ (opinion = 2 ∧ item < 2))
def included (opinion : Nat) := (List.range 4).filter (includesSecond opinion)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["אימא", "אף", "בביצים", "דברי", "רבי", "יהודה"] ∧
     (words.drop 9).take 7 = ["רבי", "אליעזר", "בן", "יעקב", "אומר", "כולן", "בגיד"] ∧
     (words.drop 19).take 4 = ["מעוך", "וכתות", "אף", "בביצים"]) ∧
    (included 0 = [0,1,2,3] ∧ included 1 = [] ∧ included 2 = [0,1]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 4 = ["מעוך", "וכתות", "אף", "בביצים"] ∧
     (words.drop 23).take 6 = ["נתוק", "וכרות", "בגיד", "אין", "בביצים", "לא"]) ∧
    (let obs := fun j i => (includesSecond i 0, includesSecond i j); ((List.range 3).map (obs 2)).eraseDups.length = 3 ∧ ((List.range 3).map (obs 1)).eraseDups.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudaAndYoseOnTheFourCategories
