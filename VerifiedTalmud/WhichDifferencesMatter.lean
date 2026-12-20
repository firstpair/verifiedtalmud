import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:12–13, 10b:17, 10b:23, 10b:26–29. For Rabbi Yehoshua’s proposed distinction use only the severe penalty criterion. Rabbi Eliezer can choose a sin offering for which the penalty does not apply. Use the three named distinctions as available grounds. With at least three available, a speaker selecting one leaves at least two unmentioned. Compare the common features of the burnt offering and bird sin offering in Abaye’s argument. Rava of Parzakya suggests to Rav Ashi that absence of a fixed price distinguishes them from a guilt offering. Test counterexamples inside the class requiring slaughter. The paschal case lies inside that class, while the bird case is outside it. Keep deviation of intent and height of blood placement as separate applications. -/
namespace Talmud.WhichDifferencesMatter
open Catalog

def paragraph12 : List String := ["שכן", "מכפרת", "על", "חייבי", "כריתות"]
def paragraph13 : List String := ["מחטאת", "דשמיעת", "הקול"]
def paragraph17 : List String := ["וליטעמיך", "האיכא", "אצבע", "האיכא", "קרן", "האיכא", "חודה", "אלא", "חד", "מתרי", "תלת", "טעמי", "נקט"]
def paragraph23 : List String := ["עולה", "תוכיח", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "קדשי", "קדשים", "ודמן", "למטה", "אף", "אני", "אביא", "אשם", "שהוא", "קודש", "קדשים", "ודמו", "למטה"]
def paragraph26 : List String := ["אי", "הכי", "חטאת", "נמי", "נימא", "אותה", "לשמה", "כשרה", "שלא", "לשמה", "פסולה", "הא", "שאר", "זבחים", "בין", "לשמן", "בין", "שלא", "לשמן", "כשרין"]
def paragraph27 : List String := ["ההוא", "אותה", "לאו", "דוקא", "דהא", "שייר", "פסח"]
def paragraph28 : List String := ["הכא", "נמי", "לאו", "דוקא", "דהא", "שייר", "עולת", "העוף"]
def paragraph29 : List String := ["בזביחה", "מיהא", "לא", "שייר", "מידי"]
def context10bp11 : List String := ["אית", "ליה", "לרבי", "אליעזר", "אף", "האשם"]
def context10bp8 : List String := ["אמר", "לו", "ר'", "יהושע", "לא", "אם", "אמרת", "בחטאת", "שכן", "דמה", "למעלה", "ולימא", "ליה", "לא", "אם", "אמרת", "בחטאת", "שכן", "נכנס", "דמה", "לפני", "ולפנים"]
def context10bp19 : List String := ["אמר", "אביי", "אשם", "דמו", "למעלה", "לא", "מצית", "אמרת", "ק\"ו", "מעולה", "ומה", "עולה", "שהיא", "כליל", "דמה", "למטה", "אשם", "שאינו", "כליל", "לא", "כל", "שכן"]
def context10bp24 : List String := ["א\"ל", "רבא", "מפרזקיא", "לרב", "אשי", "ולפרוך", "מה", "להצד", "השוה", "שבהן", "שכן", "אין", "להן", "קצבה", "תאמר", "באשם", "שיש", "לו", "קצבה"]
def context10bp21 : List String := ["חטאת", "העוף", "תוכיח"]
def context10bp25 : List String := ["אלא", "היינו", "טעמא", "דרבי", "אליעזר", "דאמר", "קרא", "(ויקרא", "ו,", "יט)", "הכהן", "המחטא", "אותה", "אותה", "דמה", "למעלה", "ואין", "דמו", "של", "אחר", "למעלה"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph17 ++ paragraph23 ++ paragraph26 ++ paragraph27 ++ paragraph28 ++ paragraph29

def common (mostHoly below fixedPrice : Bool) :=
  mostHoly && below && !fixedPrice
def exceptionInDomain (slaughter exceptional : Bool) := slaughter && exceptional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context10bp11.drop 3).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context10bp8.drop 3).take 1 = ["יהושע"]) else
  if p = «abaye» then decide ((context10bp19.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava-of-parzakya» then decide ((context10bp24.drop 1).take 2 = ["רבא", "מפרזקיא"]) else
  if p = «rav-ashi» then decide ((context10bp24.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem oathOfTestimony (sin severe : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 4 = ["מכפרת", "על", "חייבי", "כריתות"] ∧
     (words.drop 5).take 3 = ["מחטאת", "דשמיעת", "הקול"]) ∧
    ((sin = true ∧ (sin && severe) = false) ↔ sin = true ∧ severe = false) := by
  refine ⟨by decide, ?_⟩
  cases sin <;> cases severe <;> decide

theorem selectingOneGround (available : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 6 = ["האיכא", "אצבע", "האיכא", "קרן", "האיכא", "חודה"] ∧
     (words.drop 16).take 5 = ["חד", "מתרי", "תלת", "טעמי", "נקט"]) ∧
    (3 ≤ available → 2 ≤ available - 1 ∧ (available - 1) + 1 = available) := by
  refine ⟨by decide, ?_⟩
  omega

theorem priceObjection (holy low price : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava-of-parzakya» = true ∧
     inPassage «rav-ashi» = true ∧
     (context10bp21.drop 0).take 3 = ["חטאת", "העוף", "תוכיח"] ∧
     (context10bp24.drop 10).take 4 = ["שכן", "אין", "להן", "קצבה"] ∧
     (words.drop 21).take 2 = ["עולה", "תוכיח"] ∧
     (words.drop 33).take 8 = ["הצד", "השוה", "שבהן", "שהן", "קדשי", "קדשים", "ודמן", "למטה"]) ∧
    (common holy low price ≠ (holy && low) ↔ holy = true ∧ low = true ∧ price = true) := by
  refine ⟨by decide, ?_⟩
  cases holy <;> cases low <;> cases price <;> decide

theorem slaughterBoundary (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context10bp25.drop 16).take 5 = ["ואין", "דמו", "של", "אחר", "למעלה"] ∧
     (words.drop 62).take 8 = ["שאר", "זבחים", "בין", "לשמן", "בין", "שלא", "לשמן", "כשרין"] ∧
     (words.drop 74).take 3 = ["דהא", "שייר", "פסח"] ∧
     (words.drop 81).take 4 = ["דהא", "שייר", "עולת", "העוף"] ∧
     (words.drop 85).take 5 = ["בזביחה", "מיהא", "לא", "שייר", "מידי"]) ∧
    (exceptionInDomain true e ≠ exceptionInDomain false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhichDifferencesMatter
