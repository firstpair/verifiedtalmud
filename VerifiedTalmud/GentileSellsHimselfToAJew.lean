import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 46a:5–6. The first flag marks a purchase from the gentile owner, the second a gentile who sold himself. Bought from a gentile owner, the Jew acquires only the labor; a gentile who sold himself is acquired in body. The first flag marks a Jewish buyer, the second a Jewish slave. You acquire from them; they do not acquire from you, nor from one another. -/
namespace Talmud.GentileSellsHimselfToAJew
open Catalog

def paragraph5 : List String := ["אמר", "רב", "אויא", "לא", "שנו", "אלא", "בלוקח", "מן", "העובד", "כוכבים", "אבל", "עובד", "כוכבים", "גופיה", "קני"]
def paragraph6 : List String := ["דכתיב", "(ויקרא", "כה,", "מה)", "וגם", "מבני", "התושבים", "הגרים", "עמכם", "מהם", "תקנו", "אתם", "קונים", "מהם", "ולא", "הם", "קונים", "מכם", "ולא", "הם", "קונים", "זה", "מזה"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquiresBody (boughtFromOwner selfSold : Bool) : Bool := selfSold && !boughtFromOwner
abbrev mayAcquire (buyerJew slaveJew : Bool) : Bool := buyerJew && !slaveJew

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 1).take 2 = ["רב", "אויא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 10).take 5 = ["אבל", "עובד", "כוכבים", "גופיה", "קני"]) ∧
    (acquiresBody false true = true ∧ acquiresBody true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rav-avya» = true ∧
     (words.drop 26).take 7 = ["אתם", "קונים", "מהם", "ולא", "הם", "קונים", "מכם"]) ∧
    (mayAcquire b true = false ∧ mayAcquire false s = false ∧ mayAcquire true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.GentileSellsHimselfToAJew
