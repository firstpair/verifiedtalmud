import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6a:8–10, 6a:22. On Rav Aḥa Sava’s approach the distinct features of caesarean birth and blemish each fail as common explanations. Rav Ashi can still test a shared absence of exceptions. The first two flags ask whether both examples have the respective feature. Rabbi Shimon explains the lack of embellishment. For the unauthorized officiant example, varying embellishment across the two offerings does not force any difference in the validity of the act. -/
namespace Talmud.SharedGroundsAndDisputedConclusions
open Catalog

def paragraph8 : List String := ["מה", "ליוצא", "דופן", "שכן", "אינו", "קדוש", "בבכורה"]
def paragraph9 : List String := ["בעל", "מום", "יוכיח", "מה", "לבעל", "מום", "שכן", "עשה", "בו", "מקריבין", "כקריבין", "יוצא", "דופן", "יוכיח"]
def paragraph10 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שמותרים", "להדיוט", "ואסורים", "לגבוה", "וכ\"ש", "טרפה", "שאסורה", "להדיוט", "תהא", "אסורה", "לגבוה"]
def paragraph22 : List String := ["גמ׳", "למה", "לי", "למתנא", "אחד", "מנחת", "חוטא", "ואחד", "כל", "המנחות", "ליתני", "כל", "המנחות", "שקמצן", "זר", "ואונן"]
def context6ap7 : List String := ["אמר", "ליה", "רב", "אחא", "סבא", "לרב", "אשי", "יוצא", "דופן", "יוכיח", "שלא", "עשה", "בו", "מקריבין", "כקריבין", "ומותר", "להדיוט", "ואסור", "לגבוה"]
def context6ap11 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרו", "מכללן", "תאמר", "בטריפה", "שהותרה", "מכללה"]
def context6ap23 : List String := ["לר\"ש", "איצטריך", "דתניא", "א\"ר", "שמעון", "בדין", "הוא", "שתהא", "מנחת", "חוטא", "טעונה", "שמן", "ולבונה", "שלא", "יהא", "חוטא", "נשכר", "ומפני", "מה", "אינה", "טעונה", "שלא", "יהא", "קרבנו", "מהודר", "ובדין", "הוא", "שתהא", "חטאת", "חלב", "טעונה", "נסכים"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph22

def allowsInference (disqualifiesFirstborn includesPriest noException : Bool) :=
  !disqualifiesFirstborn && !includesPriest && noException
def separateRule (sinner omitDecoration outsider : Bool) :=
  (!(sinner && omitDecoration), !outsider)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-sava» then decide ((context6ap7.drop 2).take 3 = ["רב", "אחא", "סבא"]) else
  if p = «rav-ashi» then decide ((context6ap7.drop 5).take 2 = ["לרב", "אשי"]) else
  if p = «shimon-bar-yochai» then decide ((context6ap23.drop 4).take 9 = ["שמעון", "בדין", "הוא", "שתהא", "מנחת", "חוטא", "טעונה", "שמן", "ולבונה"]) else
  false

theorem shared (e : Bool) :
    (inPassage «rav-aha-sava» = true ∧
     inPassage «rav-ashi» = true ∧
     (context6ap11.drop 0).take 8 = ["מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרו", "מכללן"] ∧
     (words.drop 0).take 7 = ["מה", "ליוצא", "דופן", "שכן", "אינו", "קדוש", "בבכורה"] ∧
     (words.drop 10).take 8 = ["מה", "לבעל", "מום", "שכן", "עשה", "בו", "מקריבין", "כקריבין"] ∧
     (words.drop 33).take 7 = ["הצד", "השוה", "שבהן", "שמותרים", "להדיוט", "ואסורים", "לגבוה"]) ∧
    (allowsInference false false e = e ∧ allowsInference true false e = false ∧ allowsInference false true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem sinner (z : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context6ap23.drop 21).take 4 = ["שלא", "יהא", "קרבנו", "מהודר"] ∧
     (words.drop 48).take 9 = ["למה", "לי", "למתנא", "אחד", "מנחת", "חוטא", "ואחד", "כל", "המנחות"] ∧
     (words.drop 57).take 6 = ["ליתני", "כל", "המנחות", "שקמצן", "זר", "ואונן"]) ∧
    ((separateRule true true z).1 ≠ (separateRule false true z).1 ∧ (separateRule true true z).2 = (separateRule false true z).2) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.SharedGroundsAndDisputedConclusions
