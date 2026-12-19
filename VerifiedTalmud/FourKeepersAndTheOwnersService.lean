import VerifiedTalmud.Catalog
/-! 94b:3–14. Index agreement by zero and any necessary pulling by one. A cow already in the yard needs no later act. The alternative delays the owner’s service to the actual acquisition. Classify the five losses by ordinary principal without an exculpatory oath. A conditional double penalty for a false claim is a separate measure. Assuming normal liability and the borrower’s predominant benefit, the middle pair coincide. Whether loss is included by doubled wording or the following a fortiori argument, their schedule lies between the two extremes. -/
namespace Talmud.FourKeepersAndTheOwnersService
open Catalog

def paragraph3 : List String := ["איבעית", "אימא", "כגון", "דקיימא", "פרה", "בחצרו", "דשואל", "דלא", "מחסרא", "משיכה", "איבעית", "אימא", "דאמר", "ליה", "את", "גופך", "לא", "תשאל", "עד", "שעת", "משיכת", "פרתך"]
def paragraph4 : List String := ["תנן", "התם", "ארבעה", "שומרים", "הם", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"]
def paragraph5 : List String := ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל", "נושא", "שכר", "והשוכר", "נשבעין", "על", "השבורה", "ועל", "השבויה", "ועל", "המתה", "ומשלמים", "את", "האבידה", "ואת", "הגניבה"]
def paragraph6 : List String := ["מנא", "ה\"מ", "דתנו", "רבנן", "פרשה", "ראשונה", "נאמרה", "בש\"ח", "שניה", "בשומר", "שכר", "שלישית", "בשואל"]
def paragraph7 : List String := ["בשלמא", "שלישית", "בשואל", "מפורש", "(שמות", "כב,", "יג)", "וכי", "ישאל", "איש", "מעם", "רעהו", "ונשבר", "או", "מת", "בעליו", "אין", "עמו", "שלם", "ישלם", "אלא", "ראשונה", "בשומר", "חנם", "שניה", "בשומר", "שכר", "איפוך", "אנא"]
def paragraph8 : List String := ["מסתברא", "שניה", "בשומר", "שכר", "שכן", "חייב", "בגניבה", "ואבידה", "אדרבה", "ראשונה", "בשומר", "שכר", "שכן", "משלם", "תשלומי", "כפל", "בטוען", "טענת", "גנב"]
def paragraph9 : List String := ["אפילו", "הכי", "קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"]
def paragraph10 : List String := ["תדע", "דהא", "שואל", "כל", "הנאה", "שלו", "ואינו", "משלם", "אלא", "קרן"]
def paragraph11 : List String := ["והשואל", "כל", "הנאה", "שלו", "והא", "בעיא", "מזוני", "דקיימא", "באגם", "והא", "בעיא", "נטירה", "בנטר", "מתא", "ואיבעית", "אימא", "לא", "תימא", "כל", "הנאה", "שלו", "אלא", "אימא", "רוב", "הנאה", "שלו", "ואיבעית", "אימא", "בשאילת", "כלים"]
def paragraph12 : List String := ["נושא", "שכר", "והשוכר", "נשבעין", "על", "השבורה", "ועל", "השבויה", "ועל", "המתה", "ומשלמין", "את", "האבידה", "ואת", "הגניבה"]
def paragraph13 : List String := ["בשלמא", "גניבה", "דכתיב", "(שמות", "כב,", "יא)", "אם", "גנוב", "יגנב", "מעמו", "ישלם", "לבעליו", "אלא", "אבידה", "מנא", "לן", "דתניא", "אם", "גנוב", "יגנב", "אין", "לי", "אלא", "גניבה", "אבידה", "מנין", "ת\"ל", "אם", "גנוב", "יגנב", "מכל", "מקום"]
def paragraph14 : List String := ["הניחא", "למאן", "דאמר", "לא", "אמרינן", "דברה", "תורה", "כלשון", "בני", "אדם", "אלא", "למאן", "דאמר", "אמרינן", "דברה", "תורה", "כלשון", "בני", "אדם", "מאי", "איכא", "למימר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context94bp2 : List String := ["גמ׳", "מדקתני", "סיפא", "ואחר", "כך", "שאל", "את", "הפרה", "מכלל", "דרישא", "דקתני", "עמה", "עמה", "ממש", "עמה", "ממש", "מי", "משכחת", "לה", "פרה", "במשיכה", "ובעלים", "באמירה"]
def context94bp15 : List String := ["אמרי", "במערבא", "קל", "וחומר", "ומה", "גניבה", "שקרובה", "לאונס", "משלם", "אבידה", "שקרובה", "לפשיעה", "לא", "כל", "שכן"]
inductive Keeper where
  | free | paid | hirer | borrower
  deriving DecidableEq
inductive Loss where
  | theft | lost | broken | captured | death
  deriving DecidableEq
abbrev beginsTogether (inYard deferService : Bool) :=
  (if inYard then 0 else 1 : Nat) = (if inYard || !deferService then 0 else 1 : Nat)
def principal (k : Keeper) (loss : Loss) (includeLoss : Bool) : Bool :=
  match k with
  | .free => false
  | .borrower => true
  | .paid | .hirer => loss == .theft || (loss == .lost && includeLoss)
def extension (readDoubling useInference : Bool) := readDoubling || useInference

theorem textualCase (yard deferIt : Bool) :
    ((words.drop 3).take 7 = ["דקיימא", "פרה", "בחצרו", "דשואל", "דלא", "מחסרא", "משיכה"] ∧
     (words.drop 14).take 8 = ["את", "גופך", "לא", "תשאל", "עד", "שעת", "משיכת", "פרתך"]) ∧
    (((context94bp2.drop 19).take 4 = ["פרה", "במשיכה", "ובעלים", "באמירה"]) ∧ (beginsTogether yard deferIt ↔ yard = true ∨ deferIt = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases yard <;> cases deferIt <;> decide

theorem consequence (x : Loss) :
    ((words.drop 24).take 3 = ["ארבעה", "שומרים", "הם"] ∧
     (words.drop 33).take 9 = ["שומר", "חנם", "נשבע", "על", "הכל", "והשואל", "משלם", "את", "הכל"] ∧
     (words.drop 61).take 4 = ["פרשה", "ראשונה", "נאמרה", "בש\"ח"] ∧
     (words.drop 71).take 3 = ["שלישית", "בשואל", "מפורש"] ∧
     (words.drop 103).take 4 = ["שכן", "חייב", "בגניבה", "ואבידה"] ∧
     (words.drop 120).take 6 = ["קרנא", "בלא", "שבועה", "עדיפא", "מכפילא", "בשבועה"] ∧
     (words.drop 128).take 4 = ["שואל", "כל", "הנאה", "שלו"] ∧
     (words.drop 159).take 3 = ["רוב", "הנאה", "שלו"] ∧
     (words.drop 176).take 5 = ["ומשלמין", "את", "האבידה", "ואת", "הגניבה"] ∧
     (words.drop 208).take 5 = ["אם", "גנוב", "יגנב", "מכל", "מקום"] ∧
     (words.drop 218).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    (((context94bp15.drop 4).take 11 = ["ומה", "גניבה", "שקרובה", "לאונס", "משלם", "אבידה", "שקרובה", "לפשיעה", "לא", "כל", "שכן"]) ∧ (principal .free x true = false ∧ principal .borrower x true = true ∧ principal .paid x (extension true false) = principal .hirer x (extension false true) ∧ (principal .paid x true = true ↔ x = .theft ∨ x = .lost))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FourKeepersAndTheOwnersService
