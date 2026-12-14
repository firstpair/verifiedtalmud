import VerifiedTalmud.Catalog
/-! 39a:12–15. For Rabbi Yose bar Ḥanina’s paired conclusions, residual means a continuing requirement of ḥalitza. Restored means revival of the former prohibition. Hold all unrelated requirements fixed. Vary the two proposed obstacles independently to test which pair of answers leaves precisely one conclusion available. -/
namespace Talmud.YoseMarriageObjections
open Catalog

def paragraph12 : List String := ["כנסה", "הרי", "היא", "כו':", "למאי", "הלכתא", "א\"ר", "יוסי", "בר", "חנינא", "לומר", "שמגרשה", "בגט", "ומחזירה"]
def paragraph13 : List String := ["מגרשה", "בגט", "פשיטא", "סד\"א", "הואיל", "וכתיב", "(דברים", "כה,", "ה)", "ולקחה", "לו", "לאשה", "ויבמה", "אמר", "רחמנא", "ועדיין", "יבומי", "הראשון", "עליה", "בחליצה", "אין", "בגט", "לא", "קמ\"ל"]
def paragraph14 : List String := ["מחזירה", "פשיטא", "סד\"א", "מצוה", "דרמיא", "רחמנא", "עליה", "עבדה", "השתא", "תיקום", "עליה", "באיסור", "אשת", "אח", "קמ\"ל"]
def paragraph15 : List String := ["ואימא", "הכי", "נמי", "אמר", "קרא", "ולקחה", "לו", "לאשה", "כיון", "שלקחה", "הרי", "היא", "כאשתו", "לכל", "דבר:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev twoConclusions (residual restored : Bool) := (!residual, !restored)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 4 = ["לומר", "שמגרשה", "בגט", "ומחזירה"] ∧
     (words.drop 33).take 4 = ["בחליצה", "אין", "בגט", "לא"]) ∧
    (twoConclusions r p = (true,true) ↔ r = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (r p : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 46).take 6 = ["השתא", "תיקום", "עליה", "באיסור", "אשת", "אח"] ∧
     (words.drop 63).take 5 = ["הרי", "היא", "כאשתו", "לכל", "דבר:"]) ∧
    ((twoConclusions r p).1 ≠ (twoConclusions r p).2 ↔ r ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.YoseMarriageObjections
