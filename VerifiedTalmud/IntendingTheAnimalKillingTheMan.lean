import VerifiedTalmud.Catalog
/-! 7b:5. The first flag marks a killing done unawares, the second one who intended to kill something other than the victim. Only the one who acted unawares goes into exile. Rabba (bar Naḥmani) explains that “with intent” excludes one who meant to kill an animal and killed a person, a gentile and killed a Jew, or a nonviable infant and killed a viable one: he is not exiled. -/
namespace Talmud.IntendingTheAnimalKillingTheMan
open Catalog

def words : List String := ["(דברים", "יט,", "ד)", "בבלי", "דעת", "פרט", "למתכוין", "מתכוין", "פשיטא", "בר", "קטלא", "הוא", "אמר", "רבה", "פרט", "למתכוין", "להרוג", "את", "הבהמה", "והרג", "את", "האדם", "לכותי", "והרג", "את", "ישראל", "לנפל", "והרג", "בן", "קיימא"]

abbrev exiled (unaware intendedOther : Bool) : Bool := unaware && !intendedOther

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 12).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 3).take 4 = ["בבלי", "דעת", "פרט", "למתכוין"]) ∧
    (exiled true false = true ∧ exiled false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 8 = ["פרט", "למתכוין", "להרוג", "את", "הבהמה", "והרג", "את", "האדם"]) ∧
    (exiled u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.IntendingTheAnimalKillingTheMan
