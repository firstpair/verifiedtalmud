import VerifiedTalmud.Catalog
/-! 76a:14, 76a:15, 76a:19, 76a:20. When the second sum supersedes the first, proof of the first cannot matter. Under the alternative obligations in the opening clause an independent pair on either one can suffice. Count testimony on separate alternatives before supersession. Even with two witnesses in all, one from each group does not make a pair on either statement. Use the later reading distinguishing a usable instrument from present effect. Even with no seclusion and hence no old-document concern here, the required absence can remain incomplete. Preserve the baraita’s uncertainty in the intermediate area. In the proposed two-condition reading on the next page, reaching only Antipatris fails the Galilee branch and returning early fails the duration branch. -/
namespace Talmud.TwoWitnessPairsAndTwoTravelClauses
open Catalog

def paragraph14 : List String := ["אהייא", "אילימא", "אסיפא", "הרי", "בטל", "אלא", "ארישא"]
def paragraph15 : List String := ["פשיטא", "מהו", "דתימא", "כל", "לקיומא", "תנאי", "מצטרפין", "קמ\"ל:"]
def paragraph19 : List String := ["הרי", "זה", "גיטך", "כל", "זמן", "שאעבור", "מכנגד", "פניך", "שלשים", "יום", "היה", "הולך", "ובא", "הולך", "ובא", "הואיל", "ולא", "נתיחד", "עמה", "הרי", "זה", "גט:"]
def paragraph20 : List String := ["גמ׳", "למימרא", "דאנטיפרס", "בגליל", "הוה", "קיימא", "ורמינהי", "אנטיפרס", "ביהודה", "וכפר", "עותנאי", "בגליל", "בינתים", "מטילין", "אותו", "לחומרא", "מגורשת"]
def context76ap12 : List String := ["תנו", "רבנן", "אמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "על", "מנת", "שתשמשי", "את", "אבא", "ב'", "שנים", "וחזר", "ואמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "מאתים", "זוז", "לא", "ביטל", "דברי", "האחרון", "את", "הראשון", "רצתה", "משמשתו", "רצתה", "נותנת", "לו", "מאתים", "זוז"]
def context76ap13 : List String := ["אבל", "אמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "ע\"מ", "שתתני", "לי", "מאתים", "זוז", "וחזר", "ואמר", "לה", "בפני", "שנים", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "ג'", "מאות", "זוז", "ביטל", "דברי", "האחרון", "את", "הראשון", "ואין", "אחד", "מן", "הראשונים", "ואחד", "מן", "האחרונים", "מצטרפין"]
def context76bp6 : List String := ["ורבי", "יוחנן", "אמר", "לעולם", "פניך", "ממש", "מי", "קתני", "הרי", "זו", "מגורשת", "ה\"ז", "גט", "קתני", "דלא", "הוי", "גט", "ישן", "ולכי", "מלו", "תלתין", "יומי", "הוי", "גיטא"]
def context76bp1 : List String := ["ואינה", "מגורשת"]
def context76bp2 : List String := ["אמר", "אביי", "תרי", "תנאי", "קאמר", "לה", "אי", "מטינא", "לגליל", "לאלתר", "ליהוי", "גיטא", "ואי", "משתהינא", "באורחא", "תלתין", "יומין", "ולא", "אתינא", "ליהוי", "גיטא", "הגיע", "לאנטיפרס", "וחזר", "דלא", "לגליל", "מטא", "ולא", "אישתהויי", "נמי", "אשתהי", "תלתין", "יומין", "בטל", "תנאו:"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph19 ++ paragraph20

def established (superseded : Bool) (first lastPair : Nat) :=
  (superseded = false ∧ 2 ≤ first) ∨ 2 ≤ lastPair
def oldRisk (alone : Bool) := alone
def travel (reached : Bool) (away : Nat) := reached = true ∨ 30 ≤ away

theorem whichClause (x y : Nat) :
    ((context76ap12.drop 30).take 6 = ["לא", "ביטל", "דברי", "האחרון", "את", "הראשון"] ∧
     (context76ap13.drop 28).take 5 = ["ביטל", "דברי", "האחרון", "את", "הראשון"] ∧
     (words.drop 0).take 7 = ["אהייא", "אילימא", "אסיפא", "הרי", "בטל", "אלא", "ארישא"]) ∧
    ((established true x y ↔ 2 ≤ y) ∧ (established false x y ↔ 2 ≤ x ∨ 2 ≤ y)) := by
  refine ⟨by decide, ?_⟩
  simp [established]

theorem twoHalves (x y : Nat) :
    ((context76ap12.drop 30).take 6 = ["לא", "ביטל", "דברי", "האחרון", "את", "הראשון"] ∧
     (words.drop 10).take 5 = ["כל", "לקיומא", "תנאי", "מצטרפין", "קמ\"ל:"]) ∧
    ((2 ≤ x+y ∧ ¬established false x y) ↔ x=1 ∧ y=1) := by
  refine ⟨by decide, ?_⟩
  simp [established] <;> omega

theorem intermittent (days : Nat) :
    ((context76bp6.drop 14).take 4 = ["דלא", "הוי", "גט", "ישן"] ∧
     (words.drop 23).take 14 = ["שלשים", "יום", "היה", "הולך", "ובא", "הולך", "ובא", "הואיל", "ולא", "נתיחד", "עמה", "הרי", "זה", "גט:"]) ∧
    ((oldRisk false = false ∧ ¬travel false days) ↔ days < 30) := by
  refine ⟨by decide, ?_⟩
  simp [oldRisk,travel]

theorem border (days : Nat) :
    ((context76bp1.drop 0).take 2 = ["ואינה", "מגורשת"] ∧
     (context76bp2.drop 24).take 9 = ["דלא", "לגליל", "מטא", "ולא", "אישתהויי", "נמי", "אשתהי", "תלתין", "יומין"] ∧
     (words.drop 38).take 5 = ["למימרא", "דאנטיפרס", "בגליל", "הוה", "קיימא"] ∧
     (words.drop 44).take 10 = ["אנטיפרס", "ביהודה", "וכפר", "עותנאי", "בגליל", "בינתים", "מטילין", "אותו", "לחומרא", "מגורשת"]) ∧
    ((¬travel false days ↔ days < 30) ∧ travel true days) := by
  refine ⟨by decide, ?_⟩
  simp [travel]

end Talmud.TwoWitnessPairsAndTwoTravelClauses
