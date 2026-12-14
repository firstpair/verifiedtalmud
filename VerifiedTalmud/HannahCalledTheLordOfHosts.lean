import VerifiedTalmud.Catalog
/-! 31b:6–8. The first flag says she called God “Lord of Hosts”, the second that anyone had done so before. Hannah was the first since creation. The first flag says God created hosts upon hosts, the second that she asked only for one son. Like the poor man asking the king for a single slice, she argued that the request was small beside so much. -/
namespace Talmud.HannahCalledTheLordOfHosts
open Catalog

def paragraph6 : List String := ["ותדר", "נדר", "ותאמר", "ה'", "צבאות", "אמר", "רבי", "אלעזר", "מיום", "שברא", "הקב\"ה", "את", "עולמו", "לא", "היה", "אדם", "שקראו", "להקב\"ה", "צבאות", "עד", "שבאתה", "חנה", "וקראתו", "צבאות"]
def paragraph7 : List String := ["אמרה", "חנה", "לפני", "הקב\"ה", "רבש\"ע", "מכל", "צבאי", "צבאות", "שבראת", "בעולמך", "קשה", "בעיניך", "שתתן", "לי", "בן", "אחד"]
def paragraph8 : List String := ["משל", "למה", "הדבר", "דומה", "למלך", "בשר", "ודם", "שעשה", "סעודה", "לעבדיו", "בא", "עני", "אחד", "ועמד", "על", "הפתח", "אמר", "להם", "תנו", "לי", "פרוסה", "אחת", "ולא", "השגיחו", "עליו", "דחק", "ונכנס", "אצל", "המלך", "א\"ל", "אדוני", "המלך", "מכל", "סעודה", "שעשית", "קשה", "בעיניך", "ליתן", "לי", "פרוסה", "אחת:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev firstToSayTzevaot (saysTzevaot anyoneBefore : Bool) := saysTzevaot && !anyoneBefore
abbrev smallRequest (manyHosts oneSon : Bool) := manyHosts && oneSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 4 = ["אמר", "רבי", "אלעזר", "מיום"]) else
  if p = «hannah» then decide ((words.drop 19).take 3 = ["עד", "שבאתה", "חנה"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 13).take 9 = ["לא", "היה", "אדם", "שקראו", "להקב\"ה", "צבאות", "עד", "שבאתה", "חנה"]) ∧
    (firstToSayTzevaot s b = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (h o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 34).take 6 = ["קשה", "בעיניך", "שתתן", "לי", "בן", "אחד"]) ∧
    (smallRequest h o = true ↔ h = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.HannahCalledTheLordOfHosts
