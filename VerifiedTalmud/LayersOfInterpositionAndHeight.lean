import VerifiedTalmud.Catalog
/-! 4b:8–9, 4b:10, 4b:11–12, 4b:13, 4b:18. After Rabba bar Rav Huna’s discussion of knotted hairs, the verse includes hair itself. The remaining distinctions are extent and concern. Exchanging the two factors preserves the three levels of Rabbi Yitzḥak’s rule. Two denotes the underlying prohibition, one the protective extension and zero neither. Exactly one of majority and concern suffices for the intermediate level. Model each proposed extension by changing a single factor. Every one-step neighbor of the minority case without concern is already a decree. None carries the underlying prohibition. Double all heights to express one and a half vessel cubits plus one handbreadth. The six-handbreadth standard of Rabbi Meir works, while Rabbi Yehuda’s five for vessels falls short. Work in cubits. The least rise is the excess above twenty. The following dispute between Rav Yosef and Abaye concerns a different dimension in handbreadths. -/
namespace Talmud.LayersOfInterpositionAndHeight
open Catalog

def paragraph8 : List String := ["שערו", "נמי", "דאורייתא", "הוא", "דתניא", "ורחץ", "את", "כל", "בשרו", "את", "הטפל", "לבשרו", "וזהו", "שער"]
def paragraph9 : List String := ["כי", "אתאי", "הילכתא", "לרובו", "ולמיעוטו", "ולמקפיד", "ולשאין", "מקפיד", "וכדר'", "יצחק"]
def paragraph10 : List String := ["דאמר", "ר'", "יצחק", "דבר", "תורה", "רובו", "ומקפיד", "עליו", "חוצץ", "ושאינו", "מקפיד", "עליו", "אינו", "חוצץ", "וגזרו", "על", "רובו", "שאינו", "מקפיד", "משום", "רובו", "המקפיד", "ועל", "מיעוטו", "המקפיד", "משום", "רובו", "המקפיד"]
def paragraph11 : List String := ["וליגזור", "נמי", "על", "מיעוטו", "שאינו", "מקפיד", "משום", "מיעוטו", "המקפיד", "אי", "נמי", "משום", "רובו", "שאינו", "מקפיד"]
def paragraph12 : List String := ["היא", "גופה", "גזירה", "ואנן", "ניקום", "וניגזור", "גזירה", "לגזירה"]
def paragraph13 : List String := ["מחיצות", "דאורייתא", "נינהו"]
def paragraph18 : List String := ["היה", "גבוה", "מעשרים", "אמה", "ובא", "למעטו", "כמה", "ממעט", "כמה", "ממעט", "כמה", "דצריך", "ליה"]
def context4bp7 : List String := ["כי", "איצטריך", "הילכתא", "לשערו", "וכדרבה", "בר", "רב", "הונא", "דאמר", "רבה", "בר", "רב", "הונא", "נימא", "אחת", "קשורה", "חוצצת", "שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"]
def context4bp17 : List String := ["לר'", "מאיר", "כי", "אתאי", "הילכתא", "לגוד", "וללבוד", "ולדופן", "עקומה:"]
def context4bp15 : List String := ["לא", "צריכא", "לר'", "יהודה", "דאמר", "אמת", "בנין", "באמה", "בת", "ששה", "אמת", "כלים", "באמה", "בת", "חמשה"]
def context4bp19 : List String := ["אלא", "רחבו", "בכמה", "רב", "יוסף", "אמר", "טפח", "אביי", "אמר", "ארבעה"]
def context4bp14 : List String := ["דאמר", "מר", "ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "עשרה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph18

def grade (major bothers : Bool) :=
  if major && bothers then 2 else if major || bothers then 1 else 0
def changed (a b x y : Bool) := (a != x && b == y) || (a == x && b != y)
def doubled (cubit : Nat) := 3*cubit + 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 26).take 3 = ["יצחק", "דבר", "תורה"]) else
  if p = «rabbah-b-rav-huna» then decide ((context4bp7.drop 9).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-meir» then decide ((context4bp17.drop 1).take 4 = ["מאיר", "כי", "אתאי", "הילכתא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context4bp15.drop 3).take 4 = ["יהודה", "דאמר", "אמת", "בנין"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context4bp19.drop 3).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((context4bp19.drop 7).take 3 = ["אביי", "אמר", "ארבעה"]) else
  false

theorem hair (a b : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 5 = ["את", "הטפל", "לבשרו", "וזהו", "שער"] ∧
     (words.drop 17).take 5 = ["לרובו", "ולמיעוטו", "ולמקפיד", "ולשאין", "מקפיד"]) ∧
    (grade a b = grade b a ∧ grade true true ≠ grade false false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem levels (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 29).take 4 = ["רובו", "ומקפיד", "עליו", "חוצץ"] ∧
     (words.drop 38).take 5 = ["וגזרו", "על", "רובו", "שאינו", "מקפיד"] ∧
     (words.drop 46).take 3 = ["ועל", "מיעוטו", "המקפיד"]) ∧
    ((grade a b = 2 ↔ a = true ∧ b = true) ∧ (grade a b = 1 ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem noSecondFence (a b : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 52).take 6 = ["וליגזור", "נמי", "על", "מיעוטו", "שאינו", "מקפיד"] ∧
     (words.drop 70).take 5 = ["ואנן", "ניקום", "וניגזור", "גזירה", "לגזירה"]) ∧
    ((changed false false a b = true ↔ grade a b = 1) ∧ changed false false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem ark (c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context4bp14.drop 2).take 4 = ["ארון", "תשעה", "וכפורת", "טפח"] ∧
     (words.drop 75).take 3 = ["מחיצות", "דאורייתא", "נינהו"]) ∧
    ((doubled c = 20 ↔ c = 6) ∧ doubled 5 < 20) := by
  refine ⟨by decide, ?_⟩
  unfold doubled
  omega

theorem raisedGround (height rise : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 78).take 6 = ["היה", "גבוה", "מעשרים", "אמה", "ובא", "למעטו"] ∧
     (words.drop 88).take 3 = ["כמה", "דצריך", "ליה"]) ∧
    ((height - rise ≤ 20 ↔ height - 20 ≤ rise) ∧ height - (height - 20) ≤ 20) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LayersOfInterpositionAndHeight
