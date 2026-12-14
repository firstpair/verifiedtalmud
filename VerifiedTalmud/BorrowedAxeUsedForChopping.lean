import VerifiedTalmud.Catalog
/-! 47b:8–9. The first flag marks that he chopped with it, the second that the item is to be returned intact, as a borrowed object is. The tanna’im disagree only about a loan, which is not returned intact; for a borrowed object all agree that use alone decides. -/
namespace Talmud.BorrowedAxeUsedForChopping
open Catalog

def paragraph8 : List String := ["ואלא", "הא", "דאמר", "רב", "הונא", "השואל", "קורדום", "מחבירו", "ביקע", "בו", "קנאו", "לא", "ביקע", "בו", "לא", "קנאו", "לימא", "כתנאי", "אמרה", "לשמעתיה"]
def paragraph9 : List String := ["לא", "עד", "כאן", "לא", "פליגי", "אלא", "במלוה", "דלא", "הדרה", "בעינא", "אבל", "בשאלה", "דהדרה", "בעינא", "דברי", "הכל", "ביקע", "בו", "אין", "לא", "ביקע", "בו", "לא", "קנאו"]

def words : List String := paragraph8 ++ paragraph9
abbrev acquiredByUse (chopped returnedIntact : Bool) : Bool := chopped || !returnedIntact

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 8 = ["ביקע", "בו", "קנאו", "לא", "ביקע", "בו", "לא", "קנאו"]) ∧
    (acquiredByUse true true = true ∧ acquiredByUse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 30).take 6 = ["אבל", "בשאלה", "דהדרה", "בעינא", "דברי", "הכל"]) ∧
    (acquiredByUse c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BorrowedAxeUsedForChopping
