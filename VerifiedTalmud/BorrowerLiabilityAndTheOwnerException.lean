import VerifiedTalmud.Catalog
/-! 95a:1–17. Even under Rabbi Yoshiya’s reading, injury and death independently suffice. For theft and loss use the inference from the paid keeper despite possible recovery. Take either reply to the armed-robber objection and keep conditional double damages out of the comparison. Grant the owner-service exemption for injury and death. For the derived pair consider two sufficient routes, capping the inference at its source once the paid keeper’s exemption is established, or the final reciprocal linkage. Determine exactly when the latter adds protection. -/
namespace Talmud.BorrowerLiabilityAndTheOwnerException
open Catalog

def paragraph1 : List String := ["עד", "שיפרוט", "לך", "הכתוב", "יחדו"]
def paragraph2 : List String := ["אפילו", "תימא", "ר'", "יאשיה", "לחלק", "הכא", "לא", "צריך", "מ\"ט", "סברא", "הוא", "מה", "לי", "קטלה", "כולה", "מה", "לי", "קטלה", "פלגא"]
def paragraph3 : List String := ["גניבה", "ואבידה", "בשואל", "מנא", "לן"]
def paragraph4 : List String := ["וכ\"ת", "נילף", "משבורה", "ומתה", "מה", "לשבורה", "ומתה", "דלא", "אפשר", "למיטרח", "ואתויי", "תאמר", "בגניבה", "ואבידה", "דאפשר", "למיטרח", "ואתויי"]
def paragraph5 : List String := ["אלא", "כי", "הא", "דתניא", "(שמות", "כב,", "יג)", "ונשבר", "או", "מת", "אין", "לי", "אלא", "שבורה", "ומתה", "גניבה", "ואבידה", "מנין", "אמרת", "קל", "וחומר", "ומה", "שומר", "שכר", "שפטור", "משבורה", "ומתה", "חייב", "בגניבה", "ואבידה", "שואל", "שחייב", "בשבורה", "ומתה", "אינו", "דין", "שחייב", "בגניבה", "ואבידה", "וזה", "הוא", "קל", "וחומר", "שאין", "עליו", "תשובה"]
def paragraph6 : List String := ["מאי", "אין", "עליו", "תשובה", "וכ\"ת", "איכא", "למיפרך", "מה", "לשומר", "שכר", "שכן", "משלם", "תשלומי", "כפל", "בטוען", "טענת", "לסטים", "מזויין"]
def paragraph7 : List String := ["אפ\"ה", "קרנא", "דשואל", "עדיפא"]
def paragraph8 : List String := ["איבעית", "אימא", "קסבר", "לסטים", "מזויין", "גזלן", "הוא"]
def paragraph9 : List String := ["אשכחן", "לחיוב", "לפטור", "מנא", "לן"]
def paragraph10 : List String := ["וכי", "תימא", "נילף", "משבורה", "ומתה", "מה", "לשבורה", "ומתה", "שכן", "אונס"]
def paragraph11 : List String := ["אלא", "גמר", "משומר", "שכר", "ושומר", "שכר", "גופיה", "מנלן", "גמרי", "חיובא", "דשומר", "שכר", "מחיובא", "דשואל", "מה", "להלן", "בבעלים", "פטור", "אף", "כאן", "בבעלים", "פטור"]
def paragraph12 : List String := ["במאי", "גמר", "אי", "במה", "מצינו", "איכא", "למיפרך", "כדפרכינן", "שכן", "אונס"]
def paragraph13 : List String := ["אלא", "אמר", "קרא", "(שמות", "כב,", "יג)", "וכי", "ישאל", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "עליון", "מתחתון"]
def paragraph14 : List String := ["ואכתי", "שואל", "משומר", "שכר", "לא", "גמר", "דאיכא", "למיפרך", "מה", "לשומר", "שכר", "שכן", "פטור", "בשבורה", "ומתה", "תאמר", "בשואל", "שחייב", "בשבורה", "ומתה"]
def paragraph15 : List String := ["אלא", "גניבה", "ואבידה", "בשואל", "לחיובא", "מנלן", "דגמר", "משומר", "שכר", "דיו", "לבא", "מן", "הדין", "להיות", "כנדון", "מה", "גניבה", "ואבידה", "דשומר", "שכר", "בבעלים", "פטור", "אף", "גניבה", "ואבידה", "דשואל", "נמי", "בבעלים", "פטור"]
def paragraph16 : List String := ["הניחא", "למאן", "דאית", "ליה", "דיו", "אלא", "למאן", "דלית", "ליה", "דיו", "מאי", "איכא", "למימר"]
def paragraph17 : List String := ["אלא", "אמר", "קרא", "וכי", "ישאל", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "עליון", "מתחתון", "ותחתון", "מעליון"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context95ap2 : List String := ["אפילו", "תימא", "ר'", "יאשיה", "לחלק", "הכא", "לא", "צריך", "מ\"ט", "סברא", "הוא", "מה", "לי", "קטלה", "כולה", "מה", "לי", "קטלה", "פלגא"]
def context94bp25 : List String := ["רבי", "יונתן", "אומר", "משמע", "שניהם", "כאחד", "ומשמע", "אחד", "בפני", "עצמו"]
inductive Event where
  | breakage | death | theft | loss
  deriving DecidableEq
def paid : Event → Bool
  | .breakage | .death => false
  | _ => true
def borrowed (e : Event) := e == .breakage || e == .death || paid e
def charge (ownerServing link capRule : Bool) (e : Event) :=
  borrowed e && !(ownerServing && (!paid e || link || capRule))
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((context95ap2.drop 0).take 4 = ["אפילו", "תימא", "ר'", "יאשיה"]) else
  false

theorem textualCase (e : Event) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 0).take 5 = ["עד", "שיפרוט", "לך", "הכתוב", "יחדו"] ∧
     (words.drop 16).take 8 = ["מה", "לי", "קטלה", "כולה", "מה", "לי", "קטלה", "פלגא"] ∧
     (words.drop 24).take 5 = ["גניבה", "ואבידה", "בשואל", "מנא", "לן"] ∧
     (words.drop 43).take 3 = ["דאפשר", "למיטרח", "ואתויי"] ∧
     (words.drop 68).take 8 = ["שומר", "שכר", "שפטור", "משבורה", "ומתה", "חייב", "בגניבה", "ואבידה"] ∧
     (words.drop 102).take 4 = ["שכן", "משלם", "תשלומי", "כפל"] ∧
     (words.drop 111).take 3 = ["קרנא", "דשואל", "עדיפא"] ∧
     (words.drop 117).take 4 = ["לסטים", "מזויין", "גזלן", "הוא"]) ∧
    (((context94bp25.drop 3).take 7 = ["משמע", "שניהם", "כאחד", "ומשמע", "אחד", "בפני", "עצמו"]) ∧ (borrowed e = true ∧ (borrowed e ≠ paid e ↔ e = .breakage ∨ e = .death))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o cap : Bool) (e : Event) :
    ((words.drop 121).take 5 = ["אשכחן", "לחיוב", "לפטור", "מנא", "לן"] ∧
     (words.drop 134).take 2 = ["שכן", "אונס"] ∧
     (words.drop 150).take 8 = ["מה", "להלן", "בבעלים", "פטור", "אף", "כאן", "בבעלים", "פטור"] ∧
     (words.drop 165).take 3 = ["כדפרכינן", "שכן", "אונס"] ∧
     (words.drop 181).take 3 = ["וילמד", "עליון", "מתחתון"] ∧
     (words.drop 195).take 4 = ["שכן", "פטור", "בשבורה", "ומתה"] ∧
     (words.drop 213).take 6 = ["דיו", "לבא", "מן", "הדין", "להיות", "כנדון"] ∧
     (words.drop 239).take 4 = ["למאן", "דלית", "ליה", "דיו"] ∧
     (words.drop 256).take 5 = ["וילמד", "עליון", "מתחתון", "ותחתון", "מעליון"]) ∧
    (charge o true cap e ≠ charge o false cap e ↔ o = true ∧ cap = false ∧ paid e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> cases cap <;> decide

end Talmud.BorrowerLiabilityAndTheOwnerException
