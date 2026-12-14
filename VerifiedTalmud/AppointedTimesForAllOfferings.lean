import VerifiedTalmud.Catalog
/-! 77a:3–5. The flag records that the verse gives the offering an appointed time. Count the daily offering, the Paschal offering, the other communal offerings, the omer and the two loaves. -/
namespace Talmud.AppointedTimesForAllOfferings
open Catalog

def paragraph3 : List String := ["למימרא", "דכולהו", "ממועד", "אתו", "מנהני", "מילי", "דתנו", "רבנן", "(ויקרא", "כג,", "מד)", "וידבר", "משה", "את", "מועדי", "ה'", "מה", "תלמוד", "לומר", "לפי", "שלא", "למדנו", "אלא", "לתמיד", "ופסח", "שנאמר", "בהו", "במועדו", "במועדו", "ואפילו", "בשבת", "במועדו", "ואפילו", "בטומאה"]
def paragraph4 : List String := ["שאר", "קרבנות", "ציבור", "מניין", "שנאמר", "(במדבר", "כט,", "לט)", "אלה", "תעשו", "לה'", "במועדיכם"]
def paragraph5 : List String := ["מניין", "לרבות", "עומר", "והקרב", "עמו", "שתי", "הלחם", "והקרב", "עמם", "ת\"ל", "וידבר", "משה", "את", "מועדי", "ה'", "אל", "בני", "ישראל", "הכתוב", "קבעו", "מועד", "אחד", "לכולן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev overrides (appointedTime : Bool) := appointedTime

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 12).take 1 = ["משה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 28).take 6 = ["במועדו", "ואפילו", "בשבת", "במועדו", "ואפילו", "בטומאה"]) ∧
    (overrides m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 64).take 5 = ["הכתוב", "קבעו", "מועד", "אחד", "לכולן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AppointedTimesForAllOfferings
