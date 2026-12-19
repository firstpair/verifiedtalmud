import VerifiedTalmud.Catalog
/-! 2a:1, 2a:2–3, 2a:4, 2a:6–7. Record the offering’s validity and the owner’s fulfillment in order. A mistaken designation in an ordinary meal offering separates the two. For a sinner’s meal offering and one of jealousy, mark any wrong intention at the listed stages. Either order gives the same result. Read the limiting word with Rava’s parallel. The surviving valid but uncredited offering still requires correct performance of the remaining rites. Distinguish fulfillment of the pledge from validity as a voluntary offering. Failure of the first leaves no license to invalidate the latter. -/
namespace Talmud.SecondChangeOfIntention
open Catalog

def paragraph1 : List String := ["מתני׳", "כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "אלא", "שלא", "עלו", "לבעלים", "לשם", "חובה", "חוץ", "ממנחת", "חוטא", "ומנחת", "קנאות"]
def paragraph2 : List String := ["מנחת", "חוטא", "ומנחת", "קנאות", "שקמצן", "שלא", "לשמן", "נתן", "בכלי", "והלך", "והקטיר", "שלא", "לשמן", "או", "לשמן", "ושלא", "לשמן", "או", "שלא", "לשמן", "ולשמן", "פסולות"]
def paragraph3 : List String := ["כיצד", "לשמן", "ושלא", "לשמן", "לשם", "מנחת", "חוטא", "ולשם", "מנחת", "נדבה", "שלא", "לשמן", "ולשמן", "לשם", "מנחת", "נדבה", "ולשם", "מנחת", "חוטא:"]
def paragraph4 : List String := ["גמ׳", "למה", "למיתנא", "אלא", "ליתני", "ולא", "עלו", "לבעלים", "לשם", "חובה"]
def paragraph6 : List String := ["איבעית", "אימא", "סברא", "ואיבעית", "אימא", "קרא", "איבעית", "אימא", "סברא", "משום", "דמשני", "בה", "כל", "הני", "לישני", "בה", "וניזיל"]
def paragraph7 : List String := ["ואיבעית", "אימא", "קרא", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמור", "ועשית", "כאשר", "נדרת", "ליי'", "אלהיך", "נדבה", "נדבה", "נדר", "הוא", "קרי", "ליה", "נדר", "וקרי", "ליה", "נדבה", "אלא", "אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לאו", "יהא", "נדבה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph6 ++ paragraph7
def context2ap5 : List String := ["הא", "קמ\"ל", "לבעלים", "הוא", "דלא", "עלו", "לשום", "חובה", "הא", "מנחה", "גופה", "כשרה", "ואסור", "לשנויי", "כדרבא", "דאמר", "רבא", "עולה", "ששחטה", "שלא", "לשמה", "אסור", "לזרוק", "דמה", "שלא", "לשמה"]
def status (strict wrong : Bool) := (!(strict && wrong), !wrong)
def mixed (first second : Bool) := status true (first || second)
def stillBound (sound credited : Bool) := sound && !credited
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context2ap5.drop 14).take 3 = ["כדרבא", "דאמר", "רבא"]) else
  false

theorem ordinary  :
    ((words.drop 6).take 7 = ["כשירות", "אלא", "שלא", "עלו", "לבעלים", "לשם", "חובה"]) ∧
    (status false true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem reversedIntent (a b : Bool) :
    ((words.drop 31).take 4 = ["או", "לשמן", "ושלא", "לשמן"] ∧
     (words.drop 53).take 6 = ["לשם", "מנחת", "נדבה", "ולשם", "מנחת", "חוטא:"]) ∧
    (mixed a b = mixed b a ∧ (mixed a b).1 = (!a && !b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem limitingWord  :
    (inPassage «rava» = true ∧
     (words.drop 60).take 3 = ["למה", "למיתנא", "אלא"]) ∧
    (((context2ap5.drop 12).take 2 = ["ואסור", "לשנויי"]) ∧ (stillBound (status false true).1 (status false true).2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem voluntary  :
    (inPassage «rava» = true ∧
     (words.drop 83).take 3 = ["לישני", "בה", "וניזיל"] ∧
     (words.drop 111).take 10 = ["אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לאו", "יהא", "נדבה"]) ∧
    (status false true ≠ status true true ∧ (status false true).1 = (status false false).1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondChangeOfIntention
