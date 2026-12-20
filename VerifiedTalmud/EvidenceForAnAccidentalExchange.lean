import VerifiedTalmud.Catalog
/-! 33b:12, 33b:13. In the stated non-priestly case take the legal classification as coercion and exclude pregnancy as the passage supposes. Immediate return then cannot identify whether the exchange was inadvertent. Use the case without the previous coercion classification and with the pregnancy concern cleared. Return now requires inadvertence, consistent with Rav Yehuda’s reading and the earlier objection from Rabbi Ḥiyya’s count. -/
namespace Talmud.EvidenceForAnAccidentalExchange
open Catalog

def paragraph12 : List String := ["הכי", "נמי", "מסתברא", "דקתני", "סיפא", "אם", "היו", "קטנות", "שאינן", "ראויות", "לילד", "מחזירין", "אותן", "מיד", "ואי", "במזיד", "מי", "שריא", "הא", "לא", "קשיא", "פיתוי", "קטנה", "אונס", "נינהו", "ואונס", "בישראל", "מישרא", "שרי"]
def paragraph13 : List String := ["אלא", "דקתני", "מפרישין", "אותן", "שלשה", "חדשים", "שמא", "מעוברות", "הן", "הא", "לאו", "מעוברות", "שריין", "ואי", "במזיד", "מי", "שרי", "אלא", "לאו", "שמע", "מינה", "הוחלפו", "שמע", "מינה"]
def context33bp11 : List String := ["גמ׳", "החליפו", "מידי", "ברשיעי", "עסקינן", "ותו", "הא", "דתני", "רבי", "חייא", "הרי", "כאן", "שש", "עשרה", "חטאות", "אי", "במזיד", "מי", "איכא", "קרבן", "אמר", "רב", "יהודה", "תני", "הוחלפו"]
def context33bp10 : List String := ["ומפרישין", "אותן", "שלשה", "חדשים", "שמא", "מעוברות", "הן", "ואם", "היו", "קטנות", "שאינן", "ראויות", "לילד", "מחזירים", "אותן", "מיד", "ואם", "היו", "כהנות", "נפסלו", "מן", "התרומה:"]
def words : List String := paragraph12 ++ paragraph13

def mayReturn (mistake legallyCoerced pregnancyConcern : Bool) :=
  (mistake || legallyCoerced) && !pregnancyConcern

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context33bp11.drop 20).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-chiyya» then decide ((context33bp11.drop 8).take 2 = ["רבי", "חייא"]) else
  false

theorem firstArgument (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 7 = ["הא", "לא", "קשיא", "פיתוי", "קטנה", "אונס", "נינהו"]) ∧
    (mayReturn m true false = true ∧ mayReturn true true false = mayReturn false true false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem theWaitingPeriod (m : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context33bp10.drop 0).take 4 = ["ומפרישין", "אותן", "שלשה", "חדשים"] ∧
     (words.drop 31).take 4 = ["מפרישין", "אותן", "שלשה", "חדשים"] ∧
     (words.drop 46).take 5 = ["אלא", "לאו", "שמע", "מינה", "הוחלפו"]) ∧
    (mayReturn m false false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EvidenceForAnAccidentalExchange
