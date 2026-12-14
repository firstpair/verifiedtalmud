import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44a:4–5. The flags mark the word covenant in the verse about Achan and in the verse about circumcision. The inference needs both. One might have assumed that he did not cast off a commandment of his own body. The statement teaches against that assumption. -/
namespace Talmud.AchanAndTheCovenant
open Catalog

def paragraph4 : List String := ["ואמר", "רבי", "אילעא", "משום", "רבי", "יהודה", "בר", "מספרתא", "עכן", "מושך", "בערלתו", "היה", "כתיב", "הכא", "וגם", "עברו", "את", "בריתי", "וכתיב", "התם", "(בראשית", "יז,", "יד)", "את", "בריתי", "הפר"]
def paragraph5 : List String := ["פשיטא", "מהו", "דתימא", "במצוה", "גופיה", "לא", "פקר", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev sharedTerm (first second : Bool) := first && second
abbrev novelty (assumedExempt taught : Bool) := assumedExempt && taught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-masparta» then decide ((words.drop 5).take 3 = ["יהודה", "בר", "מספרתא"]) else
  if p = «achan» then decide ((words.drop 8).take 2 = ["עכן", "מושך"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-masparta» = true ∧
     inPassage «achan» = true ∧
     (words.drop 8).take 4 = ["עכן", "מושך", "בערלתו", "היה"]) ∧
    (sharedTerm a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-masparta» = true ∧
     inPassage «achan» = true ∧
     (words.drop 29).take 4 = ["במצוה", "גופיה", "לא", "פקר"]) ∧
    (novelty a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AchanAndTheCovenant
