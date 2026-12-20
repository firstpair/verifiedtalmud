import VerifiedTalmud.Catalog
/-! 99b:6, 99b:11–13, 99b:17–18. Rav Huna reads the bare singular restrictively, while Rav Ḥisda and Rabba bar Rav Huna allow multiple buyers. Express exclusion closes that gap for every positive count. Use denominators for one unit of teruma. Center the agent’s ten-step variation on fifty. Twenty lies twenty below even the lower bound. The larger portion is expressly valid in the owner’s example. Use the ordinary court threshold of a sixth, before the broader protection advocated by Rabban Shimon ben Gamliel. At a smaller, positive error with no inspection, a court analogy and a widow analogy diverge. Inspection is a second route to validity in the court model. -/
namespace Talmud.AnAgentsWordingAndLatitude
open Catalog

def paragraph6 : List String := ["פשיטא", "אמר", "לאחד", "ולא", "לשנים", "האמר", "ליה", "לאחד", "ולא", "לשנים", "א\"ל", "לאחד", "סתמא", "מאי"]
def paragraph11 : List String := ["ומנא", "תימרא", "דשאני", "בין", "שליח", "לבעל", "הבית"]
def paragraph12 : List String := ["דתנן", "האומר", "לשלוחו", "צא", "ותרום", "תורם", "כדעת", "בעל", "הבית", "ואם", "אינו", "יודע", "דעתו", "של", "בעל", "הבית", "תורם", "בבינונית", "אחד", "מחמשים", "פיחת", "עשרה", "או", "הוסיף", "עשרה", "תרומתו", "תרומה"]
def paragraph13 : List String := ["ואילו", "גבי", "בעל", "הבית", "תניא", "תרם", "ועלה", "בידו", "אפילו", "אחד", "מעשרים", "תרומתו", "תרומה"]
def paragraph17 : List String := ["רשב\"ג", "אומר", "מכרן", "קיים", "אם", "כן", "מה", "כח", "בית", "דין", "יפה", "אבל", "אם", "עשו", "אגרת", "בקורת", "ביניהן", "אפילו", "מכרו", "שוה", "מנה", "במאתים", "או", "שוה", "מאתים", "במנה", "מכרן", "קיים:"]
def paragraph18 : List String := ["גמ׳", "איבעיא", "להו", "שליח", "כמאן"]
def context99bp7 : List String := ["רב", "הונא", "אמר", "לאחד", "ולא", "לשנים", "רב", "חסדא", "ורבה", "בר", "רב", "הונא", "דאמרי", "תרוייהו", "לאחד", "ואפילו", "לשנים", "לאחד", "ואפילו", "למאה"]
def context99bp16 : List String := ["מתני׳", "שום", "הדיינין", "שפיחתו", "שתות", "או", "הוסיפו", "שתות", "מכרן", "בטל"]
def context100ap1 : List String := ["רבא", "אמר", "ר\"נ", "שליח", "כדיינין", "רב", "שמואל", "בר", "ביסנא", "אמר", "ר\"נ", "כאלמנה"]
def words : List String := paragraph6 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph17 ++ paragraph18

def authorized (explicit strict : Bool) (buyers : Nat) :=
  0 < buyers ∧ ((explicit || strict) = true → buyers = 1)
def ordinaryRange (n : Nat) := 40 ≤ n ∧ n ≤ 60
def valid (courtModel inspected substantial anyError : Bool) :=
  if courtModel then inspected || !substantial else !anyError

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context99bp7.drop 0).take 3 = ["רב", "הונא", "אמר"]) else
  if p = «rav-chisda» then decide ((context99bp7.drop 6).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-rav-huna» then decide ((context99bp7.drop 8).take 4 = ["ורבה", "בר", "רב", "הונא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 61).take 1 = ["רשב\"ג"]) else
  if p = «rava» then decide ((context100ap1.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem singular (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 1).take 4 = ["אמר", "לאחד", "ולא", "לשנים"] ∧
     (words.drop 10).take 4 = ["א\"ל", "לאחד", "סתמא", "מאי"]) ∧
    (0 < n → ((authorized false false n ∧ ¬ authorized false true n) ↔ 1 < n) ∧ (authorized true false n ↔ authorized true true n)) := by
  refine ⟨by decide, ?_⟩
  simp [authorized] <;> omega

theorem range (n : Nat) :
    ((words.drop 16).take 5 = ["דשאני", "בין", "שליח", "לבעל", "הבית"] ∧
     (words.drop 39).take 7 = ["אחד", "מחמשים", "פיחת", "עשרה", "או", "הוסיף", "עשרה"] ∧
     (words.drop 56).take 5 = ["אפילו", "אחד", "מעשרים", "תרומתו", "תרומה"]) ∧
    ((ordinaryRange n ↔ n ≤ 50 + 10 ∧ 50 ≤ n + 10) ∧ ¬ ordinaryRange 20 ∧ 40 - 20 = 20) := by
  refine ⟨by decide, ?_⟩
  unfold ordinaryRange
  omega

theorem analogy (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rava» = true ∧
     (context99bp16.drop 1).take 9 = ["שום", "הדיינין", "שפיחתו", "שתות", "או", "הוסיפו", "שתות", "מכרן", "בטל"] ∧
     (context100ap1.drop 3).take 2 = ["שליח", "כדיינין"] ∧
     (context100ap1.drop 11).take 1 = ["כאלמנה"] ∧
     (words.drop 65).take 7 = ["אם", "כן", "מה", "כח", "בית", "דין", "יפה"] ∧
     (words.drop 73).take 5 = ["אם", "עשו", "אגרת", "בקורת", "ביניהן"] ∧
     (words.drop 90).take 4 = ["איבעיא", "להו", "שליח", "כמאן"]) ∧
    ((valid true false s true ≠ valid false false s true ↔ s = false) ∧ valid true true s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnAgentsWordingAndLatitude
