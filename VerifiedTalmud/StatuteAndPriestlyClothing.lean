import VerifiedTalmud.Catalog
/-! 18a:1–2, 18a:3–5, 18a:7–8, 18a:9–10. Compare invalidation for deficient vestments with a proposal restricting it to services carrying the stated consequence for a non-priest. In the final reading, lacking garments, wine and unwashed hands and feet have equal disqualifying effect. This frees the earlier verse for the separate teaching about Rav. Use the verse about Aaron’s sons to test a mismatch independently of whether omission prevents atonement. The restricted proposal misses the nonessential case. Identify the larger set with the High Priest’s clothing. Testing both directions of mismatch catches excess as well as deficiency. -/
namespace Talmud.StatuteAndPriestlyClothing
open Catalog

def paragraph1 : List String := ["תלמוד", "לומר", "(ויקרא", "י,", "ט)", "חוקה", "(שמות", "כט,", "ט)", "חוקה", "לגזירה", "שוה"]
def paragraph2 : List String := ["אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "עבודה", "דזר", "חייב", "עליה", "מיתה", "אבל", "עבודה", "דאין", "זר", "חייב", "עליה", "מיתה", "אימא", "לא", "קמ\"ל"]
def paragraph3 : List String := ["אשכחן", "מחוסר", "בגדים", "שתויי", "יין", "מנלן", "אתיא", "חוקה", "חוקה", "ממחוסר", "בגדים"]
def paragraph4 : List String := ["והא", "תנא", "ולהבדיל", "בין", "וגו'", "קא", "נסיב", "לה", "מקמי", "דליקום", "גזירה", "שוה"]
def paragraph5 : List String := ["והא", "תנא", "מחוסר", "בגדים", "הוא", "דקא", "יליף", "משתויי", "יין", "ה\"ק", "מנין", "שלא", "נחלקו", "בין", "מחוסר", "בגדים", "לשתויי", "יין", "ושלא", "רחוץ", "ידים", "ורגלים", "תלמוד", "לומר", "חוקה", "חוקה", "לגזירה", "שוה"]
def paragraph7 : List String := ["אכתי", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "א,", "ז)", "ונתנו", "בני", "אהרן", "הכהן", "בכיהונו", "לימד", "על", "כהן", "גדול", "שלבש", "בגדי", "כהן", "הדיוט", "ועבד", "עבודתו", "פסולה"]
def paragraph8 : List String := ["אי", "מהתם", "הוה", "אמינא", "ה\"מ", "עבודה", "דמעכבא", "כפרה", "אבל", "עבודה", "דלא", "מעכבא", "כפרה", "לא"]
def paragraph9 : List String := ["ואכתי", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "א,", "ח)", "וערכו", "בני", "אהרן", "הכהנים", "את", "הנתחים", "וגו'", "הכהנים", "בכיהונן", "מכאן", "לכהן", "הדיוט", "שלבש", "בגדי", "כהן", "גדול", "ועבד", "עבודתו", "פסולה"]
def paragraph10 : List String := ["אי", "מהתם", "הוה", "אמינא", "הני", "מילי", "חיסור", "אבל", "ייתור", "לא", "קמ\"ל:"]
def context17bp7 : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא", "דתניא", "מנין", "לשתויי", "יין", "שאם", "עבד", "חילל", "תלמוד", "לומר", "(ויקרא", "י,", "ט)", "יין", "ושכר", "אל", "תשת", "וגו'", "(ויקרא", "י,", "י)", "ולהבדיל", "בין", "הקודש", "ובין", "החול", "מחוסר", "בגדים", "ושלא", "רחוץ", "ידים", "ורגלים", "מנין"]
def context18ap6 : List String := ["אלא", "להבדיל", "למה", "לי", "לכדרב", "דרב", "לא", "מוקים", "אמורא", "עליה", "מיומא", "טבא", "לחבריה", "משום", "שכרות"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def invalid (lacking wine unwashed : Bool) := lacking || wine || unwashed
def wrongSet (high extraSet : Bool) := decide (high ≠ extraSet)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 93).take 2 = ["בני", "אהרן"]) else
  false

theorem moreThanCapitalCases (d capital : Bool) :
    ((context17bp7.drop 7).take 5 = ["לשתויי", "יין", "שאם", "עבד", "חילל"] ∧
     (context17bp7.drop 30).take 7 = ["מחוסר", "בגדים", "ושלא", "רחוץ", "ידים", "ורגלים", "מנין"] ∧
     (words.drop 9).take 3 = ["חוקה", "לגזירה", "שוה"] ∧
     (words.drop 24).take 6 = ["עבודה", "דאין", "זר", "חייב", "עליה", "מיתה"]) ∧
    (invalid d false false ≠ (d && capital) ↔ d = true ∧ capital = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases capital <;> decide

theorem threeEquivalentDefects (g w u : Bool) :
    ((context18ap6.drop 5).take 4 = ["דרב", "לא", "מוקים", "אמורא"] ∧
     (words.drop 36).take 3 = ["שתויי", "יין", "מנלן"] ∧
     (words.drop 52).take 4 = ["מקמי", "דליקום", "גזירה", "שוה"] ∧
     (words.drop 67).take 11 = ["שלא", "נחלקו", "בין", "מחוסר", "בגדים", "לשתויי", "יין", "ושלא", "רחוץ", "ידים", "ורגלים"]) ∧
    (invalid g w u = invalid w u g ∧ invalid g w u = invalid u w g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> cases u <;> decide

theorem tooFew (essential : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 92).take 3 = ["ונתנו", "בני", "אהרן"] ∧
     (words.drop 101).take 4 = ["שלבש", "בגדי", "כהן", "הדיוט"] ∧
     (words.drop 117).take 4 = ["עבודה", "דלא", "מעכבא", "כפרה"]) ∧
    (wrongSet true false ≠ (wrongSet true false && essential) ↔ essential = false) := by
  refine ⟨by decide, ?_⟩
  cases essential <;> decide

theorem tooMany (h g : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 130).take 3 = ["וערכו", "בני", "אהרן"] ∧
     (words.drop 140).take 6 = ["לכהן", "הדיוט", "שלבש", "בגדי", "כהן", "גדול"] ∧
     (words.drop 155).take 4 = ["חיסור", "אבל", "ייתור", "לא"]) ∧
    (wrongSet h g ≠ (h && !g) ↔ h = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases g <;> decide

end Talmud.StatuteAndPriestlyClothing
