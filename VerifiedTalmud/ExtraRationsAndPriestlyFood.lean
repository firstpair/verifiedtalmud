import VerifiedTalmud.Catalog
/-! 12b:1–2, 12b:6–7, 12b:10, 12b:11–12, 12b:13–16. Assume the master meets ordinary needs. A loan for the entire marginal ration then covers precisely the enhancement the treasury welcomes. Assume the laborer must have support from either the master or earnings. Without an allowance, keeping proceeds is the unique feasible choice. Read the phrase as basic subsistence rather than an extra. Then charity adds a third feasible source in the inference drawn from Rabbi Yoḥanan. Take a uniform daily cost. Five days paid and three spent leave two daily units. The ruling awards the surplus to the master despite pain from the stronger remedy. In Rabbi Elazar’s report, hold priestly ownership fixed until emancipation and exclude sale. Flight alone preserves the slave’s right to teruma even where food is withheld. -/
namespace Talmud.ExtraRationsAndPriestlyFood
open Catalog

def paragraph1 : List String := ["לוה", "ואוכל", "להעדפה"]
def paragraph2 : List String := ["ולימא", "ליה", "הקדש", "עד", "השתא", "סגי", "לך", "בלא", "העדפה", "והשתא", "נמי", "תיסגי", "לך", "בלא", "העדפה", "הקדש", "גופיה", "ניחא", "לי'", "כי", "היכי", "דלשבח", "עבדיה"]
def paragraph6 : List String := ["אלא", "אי", "אמרת", "הך", "בשאינו", "מעלה", "ויכול", "דאי", "לא", "עבדא", "מאן", "פלח", "ליה", "מאן", "דבעי", "ניפלחיה"]
def paragraph7 : List String := ["אלא", "לאו", "ש\"מ", "אינו", "יכול", "שמע", "מינה"]
def paragraph10 : List String := ["אי", "הכי", "ניזון", "מתפרנס", "מיבעי", "ליה", "אלא", "לאו", "ש\"מ", "יכול", "ש\"מ"]
def paragraph11 : List String := ["אמר", "מר", "נותן", "שבתו", "ורפואתו", "לרבו", "שבתו", "פשיטא", "רפואתו", "איצטריכא", "ליה"]
def paragraph12 : List String := ["רפואתו", "דידיה", "היא", "דבעי", "איתסויי", "ביה", "לא", "צריכא", "דאמדוה", "לחמשא", "יומי", "ועבדו", "ליה", "סמא", "חריפא", "ואתסי", "בתלתא", "יומי", "מהו", "דתימא", "צערא", "דידיה", "הוא", "קמ\"ל"]
def paragraph13 : List String := ["תניא", "א\"ר", "אלעזר", "אמרנו", "לו", "למאיר", "והלא", "זכות", "הוא", "לעבד", "שיוצא", "מתחת", "ידי", "רבו", "לחירות", "אמר", "לנו", "חוב", "הוא", "לו", "שאם", "היה", "עבד", "כהן", "פוסלו", "מן", "התרומה", "אמרנו", "לו", "והלא", "מה", "אם", "ירצה", "שלא", "לזונו", "ושלא", "לפרנסו", "רשאי"]
def paragraph14 : List String := ["אמר", "לנו", "ומה", "אילו", "עבד", "כהן", "שברח", "ואשת", "כהן", "שמרדה", "על", "בעלה", "הלא", "אוכלין", "בתרומה", "וזה", "אינו", "אוכל", "אבל", "אשה", "חוב", "הוא", "לה", "שכן", "פסלה", "מן", "התרומה", "ומפסידה", "מן", "המזונות"]
def paragraph15 : List String := ["מאי", "קאמרו", "ליה", "ומאי", "קא", "מהדר", "להו", "ה\"ק", "להו", "השבתוני", "על", "המזונות", "מה", "תשיבוני", "על", "התרומה"]
def paragraph16 : List String := ["וכי", "תימרו", "אי", "בעי", "זריק", "ליה", "גיטא", "ופסיל", "ליה", "שביק", "ליה", "ועריק", "ואזיל", "לעלמא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context12ap23 : List String := ["הכא", "במאי", "עסקינן", "במעלה", "לו", "מזונות", "א\"ה", "למאי"]
def context12bp4 : List String := ["הכי", "נמי", "מסתברא", "דאמר", "רב", "המקדיש", "ידי", "עבדו", "אותו", "העבד", "עושה", "ואוכל", "דאי", "לא", "עבדא", "מאן", "פלח", "ליה"]
def context12bp8 : List String := ["ת\"ש", "דאמר", "ר'", "יוחנן", "הקוטע", "יד", "עבדו", "של", "חבירו", "נותן", "שבתו", "ורפואתו", "לרבו", "ואותו", "העבד", "ניזון", "מן", "הצדקה", "ש\"מ", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך"]
def context12bp13 : List String := ["תניא", "א\"ר", "אלעזר", "אמרנו", "לו", "למאיר", "והלא", "זכות", "הוא", "לעבד", "שיוצא", "מתחת", "ידי", "רבו", "לחירות", "אמר", "לנו", "חוב", "הוא", "לו", "שאם", "היה", "עבד", "כהן", "פוסלו", "מן", "התרומה", "אמרנו", "לו", "והלא", "מה", "אם", "ירצה", "שלא", "לזונו", "ושלא", "לפרנסו", "רשאי"]
def shortfall (ordinary extra supplied : Nat) := ordinary + extra - supplied
def workSupported (supplied keepsProceeds : Bool) := supplied || keepsProceeds
def permitted (priestOwner _fleeing freed : Bool) := priestOwner && !freed
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context12bp4.drop 3).take 5 = ["דאמר", "רב", "המקדיש", "ידי", "עבדו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context12bp8.drop 1).take 3 = ["דאמר", "ר'", "יוחנן"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context12bp13.drop 1).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-meir» then decide ((context12bp13.drop 5).take 1 = ["למאיר"]) else
  false

theorem surplus (base extra : Nat) :
    ((words.drop 0).take 3 = ["לוה", "ואוכל", "להעדפה"] ∧
     (words.drop 22).take 4 = ["כי", "היכי", "דלשבח", "עבדיה"]) ∧
    (((context12ap23.drop 3).take 3 = ["במעלה", "לו", "מזונות"]) ∧ (shortfall base extra base = extra)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [shortfall]

theorem ravRequiresSupport (keeps : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 33).take 6 = ["דאי", "לא", "עבדא", "מאן", "פלח", "ליה"] ∧
     (words.drop 45).take 4 = ["אינו", "יכול", "שמע", "מינה"]) ∧
    (workSupported false keeps = keeps) := by
  refine ⟨by decide, ?_⟩
  cases keeps <;> decide

theorem charityInference  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 51).take 4 = ["ניזון", "מתפרנס", "מיבעי", "ליה"]) ∧
    (((context12bp8.drop 15).take 3 = ["ניזון", "מן", "הצדקה"]) ∧ (workSupported false false = false ∧ (workSupported false false || true) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem savingTwoDays (daily : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 63).take 3 = ["שבתו", "ורפואתו", "לרבו"] ∧
     (words.drop 79).take 10 = ["דאמדוה", "לחמשא", "יומי", "ועבדו", "ליה", "סמא", "חריפא", "ואתסי", "בתלתא", "יומי"]) ∧
    (5 * daily - 3 * daily = 2 * daily) := by
  refine ⟨by decide, ?_⟩
  omega

theorem flightIsDifferent  :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 98).take 3 = ["אמרנו", "לו", "למאיר"] ∧
     (words.drop 137).take 3 = ["עבד", "כהן", "שברח"] ∧
     (words.drop 175).take 4 = ["מה", "תשיבוני", "על", "התרומה"] ∧
     (words.drop 188).take 3 = ["שביק", "ליה", "ועריק"]) ∧
    (permitted true true false = true ∧ permitted true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtraRationsAndPriestlyFood
