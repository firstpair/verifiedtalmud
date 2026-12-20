import VerifiedTalmud.Catalog
/-! 29a:8, 29a:14, 29a:15, 29a:16–17. Represent the two readings of the heading by a duty incumbent on the parent or a child’s reverence for parents. Compare a father with a mother in the first and a son with a daughter in the second. Rav Yehuda’s reply avoids excluding daughters from reverence. In the school of Rabbi Yishmael, the command to strengthen Joshua illustrates encouragement. The other verse gives present and generational scope. A later generation needs the latter extension even if the immediate command is accepted. Hold the qualifying conditions fixed by the first flag. Payment by the father removes the outstanding act only for someone already within the rule. Distinguish membership in the class obligated in self-redemption from an outstanding payment. The text links that class to those for whom others owe redemption, then uses it to determine responsibility for another eligible child. -/
namespace Talmud.ObligationsBetweenTheGenerations
open Catalog

def paragraph8 : List String := ["גמ׳", "מאי", "כל", "מצות", "הבן", "על", "האב", "אילימא", "כל", "מצות", "דמיחייב", "ברא", "למיעבד", "לאבא", "נשים", "פטורות", "והתניא", "איש", "אין", "לי", "אלא", "איש", "אשה", "מנין", "כשהוא", "אומר", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "הרי", "כאן", "שנים"]
def paragraph14 : List String := ["זירוז", "דכתיב", "(דברים", "ג,", "כח)", "וצו", "את", "יהושע", "וחזקהו", "ואמצהו", "מיד", "ולדורות", "דכתיב", "(במדבר", "טו,", "כג)", "מן", "היום", "אשר", "צוה", "ה'", "והלאה", "לדורותיכם:"]
def paragraph15 : List String := ["לפדותו:", "מנלן", "דכתיב", "(שמות", "לד,", "כ)", "כל", "בכור", "בניך", "תפדה", "והיכא", "דלא", "פרקיה", "אבוה", "מיחייב", "איהו", "למפרקיה", "דכתיב", "(במדבר", "יח,", "טו)", "פדה", "תפדה"]
def paragraph16 : List String := ["ואיהי", "מנלן", "דלא", "מיפקדה", "דכתיב", "תיפדה", "תפדה", "כל", "שמצווה", "לפדות", "את", "עצמו", "מצווה", "לפדות", "את", "אחרים", "וכל", "שאינו", "מצווה", "לפדות", "את", "עצמו", "אינו", "מצווה", "לפדות", "אחרים"]
def paragraph17 : List String := ["ואיהי", "מנלן", "דלא", "מיחייבא", "למיפרק", "נפשה", "דכתיב", "תפדה", "תיפדה", "כל", "שאחרים", "מצווים", "לפדותו", "מצווה", "לפדות", "את", "עצמו", "וכל", "שאין", "אחרים", "מצווים", "לפדותו", "אין", "מצווה", "לפדות", "את", "עצמו", "ומנין", "שאין", "אחרים", "מצווין", "לפדותה", "דאמר", "קרא", "(שמות", "לד,", "כ)", "כל", "בכור", "בניך", "תפדה", "בניך", "ולא", "בנותיך"]
def context29ap9 : List String := ["אמר", "רב", "יהודה", "ה\"ק", "כל", "מצות", "הבן", "המוטלות", "על", "האב", "לעשות", "לבנו", "אנשים", "חייבין", "ונשים", "פטורות"]
def context29ap13 : List String := ["אשכחן", "מיד", "לדורות", "מנלן", "תנא", "דבי", "ר'", "ישמעאל", "כל", "מקום", "שנאמר", "צו", "אינו", "אלא", "זירוז", "מיד", "ולדורות"]
def words : List String := paragraph8 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

def party (parentDuty male : Bool) := !parentDuty || male
def own (covered fatherPaid : Bool) := covered && !fatherPaid
def duty (othersOweForSelf inScope : Bool) := othersOweForSelf && inScope

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context29ap9.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «joshua» then decide ((words.drop 42).take 2 = ["את", "יהושע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context29ap13.drop 7).take 3 = ["ישמעאל", "כל", "מקום"]) else
  false

theorem direction (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 8 = ["כל", "מצות", "דמיחייב", "ברא", "למיעבד", "לאבא", "נשים", "פטורות"] ∧
     (words.drop 29).take 7 = ["איש", "אמו", "ואביו", "תיראו", "הרי", "כאן", "שנים"]) ∧
    (party true m ≠ party false m ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem command (now first later : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «joshua» = true ∧
     (context29ap13.drop 14).take 3 = ["זירוז", "מיד", "ולדורות"] ∧
     (words.drop 41).take 5 = ["וצו", "את", "יהושע", "וחזקהו", "ואמצהו"] ∧
     (words.drop 46).take 2 = ["מיד", "ולדורות"] ∧
     (words.drop 52).take 4 = ["מן", "היום", "אשר", "צוה"]) ∧
    ((now && (first || later)) ≠ (now && first) ↔ now = true ∧ first = false ∧ later = true) := by
  refine ⟨by decide, ?_⟩
  cases now <;> cases first <;> cases later <;> decide

theorem unredeemed (c : Bool) :
    ((words.drop 65).take 4 = ["כל", "בכור", "בניך", "תפדה"] ∧
     (words.drop 69).take 7 = ["והיכא", "דלא", "פרקיה", "אבוה", "מיחייב", "איהו", "למפרקיה"]) ∧
    (own c false ≠ own c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem linkedDuties (c e : Bool) :
    ((words.drop 89).take 9 = ["כל", "שמצווה", "לפדות", "את", "עצמו", "מצווה", "לפדות", "את", "אחרים"] ∧
     (words.drop 117).take 8 = ["כל", "שאחרים", "מצווים", "לפדותו", "מצווה", "לפדות", "את", "עצמו"] ∧
     (words.drop 149).take 3 = ["בניך", "ולא", "בנותיך"]) ∧
    (duty (duty c true) e = true ↔ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.ObligationsBetweenTheGenerations
