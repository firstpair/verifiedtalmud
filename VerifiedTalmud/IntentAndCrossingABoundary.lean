import VerifiedTalmud.Catalog
/-! 82b:1, 82b:2–3, 82b:7–8, 82b:12–13, 82b:20. Compare a place where blood and portions are offered with the full threefold description that also admits eating the meat. For the two thoughts tested, use separate disqualifying grounds of wrong time and wrong place. This concerns invalidation alone. For meat otherwise permitted, crossing its own outer limit supplies an independent prohibition. The proposed analogy from meat carried inward would not capture that case. Use Rava’s parallel. If the first term covered only a fixed term of service, exclusion of a permanent acquisition would still be missing. Requiring both terms removes that possibility. Keep track of physical removal separately from treating the two positions as one legal place. The case distinguishes the two readings only after movement. The text leaves it unresolved. -/
namespace Talmud.IntentAndCrossingABoundary
open Catalog

def paragraph1 : List String := ["מקום", "שיהא", "משולש", "בדם", "בבשר", "באימורים"]
def paragraph2 : List String := ["ולא", "תהא", "מחשבה", "פוסלת", "בחוץ", "מקל", "וחומר", "ומה", "מקום", "שפסל", "דם", "שבפנים", "את", "שבחוץ", "אין", "מחשבה", "פוסלת", "בפנים", "מקום", "שלא", "פסל", "דם", "שבחוץ", "את", "שבפנים", "אינו", "דין", "שלא", "יהא", "פוסל", "מחשבה", "בחוץ"]
def paragraph3 : List String := ["ת\"ל", "שלישי", "חוץ", "לזמנו", "פיגול", "חוץ", "למקומו"]
def paragraph7 : List String := ["ק\"ו", "מעתה", "ומה", "במקום", "שפסל", "דם", "שבפנים", "את", "שבחוץ", "בשר", "הנכנס", "לפנים", "כשר", "מקום", "שלא", "פסל", "דם", "שבחוץ", "את", "שבפנים", "בשר", "היוצא", "לחוץ", "אינו", "דין", "שכשר"]
def paragraph8 : List String := ["הרי", "הוא", "אומר", "(שמות", "כב,", "ל)", "ובשר", "בשדה", "טרפה", "לא", "תאכלו", "כיון", "שיצא", "בשר", "חוץ", "למחיצתו", "נאסר"]
def paragraph12 : List String := ["יאמר", "תושב", "ואל", "יאמר", "שכיר", "ואני", "אומר", "קנוי", "קנין", "עולם", "אינו", "אוכל", "קנוי", "קנין", "שנים", "לא", "כ\"ש"]
def paragraph13 : List String := ["אילו", "כן", "הייתי", "אומר", "תושב", "זה", "קנוי", "קנין", "שנים", "אבל", "קנוי", "קנין", "עולם", "יהא", "אוכל", "בא", "שכיר", "ולימד", "על", "תושב", "שזה", "קנוי", "קנין", "עולם", "וזה", "קנוי", "קנין", "שנים", "ואינו", "אוכל"]
def paragraph20 : List String := ["ואם", "תימצי", "לומר", "הואיל", "ונפק", "נפק", "הזה", "מדמן", "על", "הפרכת"]
def context82bp10 : List String := ["ויאמר", "קודש", "ואל", "יאמר", "פנימה", "אמר", "רבא", "בא", "זה", "ולימד", "על", "זה", "מידי", "דהוה", "אתושב", "ושכיר"]
def context82ap22 : List String := ["הרי", "הוא", "אומר", "(ויקרא", "ז,", "יז)", "ביום", "השלישי"]
def context82bp11 : List String := ["דתניא", "תושב", "זה", "קנוי", "קנין", "עולם", "שכיר", "זה", "קנוי", "קנין", "שנים"]
def context82bp18 : List String := ["ואם", "תימצי", "לומר", "שלא", "במקומן", "הוא", "פר", "ושעיר", "של", "יום", "הכיפורים", "שהזה", "מדמן", "על", "הבדים", "והוציאן", "להיכל", "והכניסן", "מהו"]
def context83ap1 : List String := ["והוציאו", "למזבח", "והכניסן", "מהו"]
def context83ap2 : List String := ["הכא", "ודאי", "חד", "מקום", "הוא", "או", "[דילמא]", "יציאה", "קרינא", "ביה", "תיקו:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13 ++ paragraph20

def triple (blood meat portions : Bool) := blood && meat && portions
def returnProblem (crossed singlePlace : Bool) := crossed && !singlePlace

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context82bp10.drop 5).take 2 = ["אמר", "רבא"]) else
  false

theorem threeUses (b m p : Bool) :
    ((context82ap22.drop 6).take 2 = ["ביום", "השלישי"] ∧
     (words.drop 0).take 6 = ["מקום", "שיהא", "משולש", "בדם", "בבשר", "באימורים"]) ∧
    (triple b m p ≠ (b && p) ↔ b = true ∧ m = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> cases p <;> decide

theorem independentGrounds (late outside : Bool) :
    ((words.drop 6).take 5 = ["ולא", "תהא", "מחשבה", "פוסלת", "בחוץ"] ∧
     (words.drop 39).take 6 = ["שלישי", "חוץ", "לזמנו", "פיגול", "חוץ", "למקומו"]) ∧
    ((late || outside) ≠ late ↔ late = false ∧ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases late <;> cases outside <;> decide

theorem meatItself (eligible left : Bool) :
    ((words.drop 65).take 6 = ["בשר", "היוצא", "לחוץ", "אינו", "דין", "שכשר"] ∧
     (words.drop 82).take 6 = ["כיון", "שיצא", "בשר", "חוץ", "למחיצתו", "נאסר"]) ∧
    ((eligible && !left) ≠ eligible ↔ eligible = true ∧ left = true) := by
  refine ⟨by decide, ?_⟩
  cases eligible <;> cases left <;> decide

theorem twoTerms (years lifelong : Bool) :
    (inPassage «rava» = true ∧
     (context82bp11.drop 1).take 5 = ["תושב", "זה", "קנוי", "קנין", "עולם"] ∧
     (words.drop 88).take 5 = ["יאמר", "תושב", "ואל", "יאמר", "שכיר"] ∧
     (words.drop 120).take 5 = ["בא", "שכיר", "ולימד", "על", "תושב"]) ∧
    ((years && lifelong) ≠ years ↔ years = true ∧ lifelong = false) := by
  refine ⟨by decide, ?_⟩
  cases years <;> cases lifelong <;> decide

theorem reentry (c : Bool) :
    (inPassage «rava» = true ∧
     (context82bp18.drop 15).take 4 = ["והוציאן", "להיכל", "והכניסן", "מהו"] ∧
     (context83ap1.drop 0).take 4 = ["והוציאו", "למזבח", "והכניסן", "מהו"] ∧
     (context83ap2.drop 7).take 4 = ["יציאה", "קרינא", "ביה", "תיקו:"] ∧
     (words.drop 138).take 7 = ["הואיל", "ונפק", "נפק", "הזה", "מדמן", "על", "הפרכת"]) ∧
    (returnProblem c false ≠ returnProblem c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.IntentAndCrossingABoundary
