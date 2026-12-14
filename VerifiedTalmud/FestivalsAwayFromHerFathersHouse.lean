import VerifiedTalmud.Catalog
/-! 71b:12–13. A vow covering one festival lets him keep her, one covering three requires divorce. The flag marks a wife eager to visit her father’s house. Rabba bar Ulla resolves the clauses: two festivals require divorce for a wife eager to go, not otherwise. Abaye instead sets the later clause in a priest’s wife on Rabbi Yehuda’s view. -/
namespace Talmud.FestivalsAwayFromHerFathersHouse
open Catalog

def paragraph12 : List String := ["גמ׳", "הא", "גופא", "קשיא", "אמרת", "רגל", "אחד", "יקיים", "הא", "שנים", "יוציא", "ויתן", "כתובה", "אימא", "סיפא", "שלשה", "יוציא", "ויתן", "כתובה", "הא", "שנים", "יקיים"]
def paragraph13 : List String := ["אמר", "אביי", "סיפא", "אתאן", "לכהנת", "ורבי", "יהודה", "היא", "רבה", "בר", "עולא", "אמר", "לא", "קשיא", "כאן", "ברדופה", "כאן", "בשאינה", "רדופה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mustDivorce (festivals : Nat) (eager : Bool) : Bool := if eager then decide (2 ≤ festivals) else decide (3 ≤ festivals)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 1 = ["אביי"]) else
  if p = «rava-bar-ulla» then decide ((words.drop 30).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 4).take 9 = ["אמרת", "רגל", "אחד", "יקיים", "הא", "שנים", "יוציא", "ויתן", "כתובה"]) ∧
    (mustDivorce 1 e = false ∧ mustDivorce 3 e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 36).take 5 = ["כאן", "ברדופה", "כאן", "בשאינה", "רדופה"]) ∧
    (mustDivorce 2 e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FestivalsAwayFromHerFathersHouse
