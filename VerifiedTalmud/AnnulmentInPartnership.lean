import VerifiedTalmud.Catalog
/-! 29b:15. The flags record annulment by her father and by her betrothed. Rav Naḥman bar Yitzḥak reads the singular verb as annulment in partnership. -/
namespace Talmud.AnnulmentInPartnership
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "נישואין", "עושה", "משום", "הכי", "מיפר", "אלא", "אי", "אמרת", "אירוסין", "עושה", "היכי", "מצי", "מיפר", "והתנן", "נערה", "המאורסה", "אביה", "ובעלה", "מפירים", "נדריה", "אמר", "רב", "נחמן", "בר", "יצחק", "מאי", "מיפר", "מיפר", "בשותפות"]

abbrev annulled (father husband : Bool) := father && husband

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 25).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 4 = ["אביה", "ובעלה", "מפירים", "נדריה"]) ∧
    (annulled f h = true ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 30).take 2 = ["מיפר", "בשותפות"]) ∧
    (annulled false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AnnulmentInPartnership
