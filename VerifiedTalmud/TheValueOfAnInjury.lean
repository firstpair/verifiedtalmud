import VerifiedTalmud.Catalog
/-! 83b:3–4, 83b:5–6, 83b:7–9, 83b:10–13, 83b:14–16, 83b:17–18, 83b:19. Take pain as the separately assessed sum, including pain without a wound. A recurrence before full healing is chargeable if caused by the blow. Unrelated symptoms or complete healing leave just pain in this subtotal. After permanent loss has already been compensated, use the daily rate for guarding cucumbers. Hold pain, medical costs and the separate assessment for humiliation of this person by this offender fixed. The comparison to injury of an animal points to payment. The prohibition of ransom expressly names a murderer. Test the narrower claim that this bar alone does not preclude payment for permanent injury. The first wording taken in isolation concerns killing. The response uses adjacent injury provisions and also the language of giving. Treat these as two independent supports in the response, not as a general rule for interpreting verses. Choosing nonfatal damage favors the animal case, while choosing a human victim favors the homicide case. The competing rankings explain the appeal to the separate ransom verse. The first test prohibits simultaneous payment and capital punishment. A payment in place of the penalty passes that test alone but fails the homicide ransom prohibition. Track the availability of bodily retaliation and monetary compensation in that order. The rejected choice permits either. The analogy fixes compensation, removing the first option only. -/
namespace Talmud.TheValueOfAnInjury
open Catalog

def paragraph3 : List String := ["צער", "כואו", "(או)", "בשפוד", "או", "במסמר", "ואפילו", "על", "ציפורנו", "מקום", "שאינו", "עושה", "חבורה", "אומדין", "כמה", "אדם", "כיוצא", "בזה", "רוצה", "ליטול", "להיות", "מצטער", "כך:"]
def paragraph4 : List String := ["ריפוי", "הכהו", "חייב", "לרפאותו", "עלה", "בו", "צמחים", "אם", "מחמת", "המכה", "חייב", "שלא", "מחמת", "המכה", "פטור", "חייתה", "ונסתרה", "חייתה", "ונסתרה", "חייב", "לרפאותו", "חייתה", "כל", "צורכה", "אינו", "חייב", "לרפאותו:"]
def paragraph5 : List String := ["שבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "קישואין", "שכבר", "נתן", "לו", "דמי", "ידו", "ודמי", "רגלו:"]
def paragraph6 : List String := ["בושת", "הכל", "לפי", "המבייש", "והמתבייש:"]
def paragraph7 : List String := ["גמ׳", "אמאי", "(שמות", "כא,", "כד)", "עין", "תחת", "עין", "אמר", "רחמנא", "אימא", "עין", "ממש"]
def paragraph8 : List String := ["לא", "סלקא", "דעתך", "דתניא", "יכול", "סימא", "את", "עינו", "מסמא", "את", "עינו", "קטע", "את", "ידו", "מקטע", "את", "ידו", "שיבר", "את", "רגלו", "משבר", "את", "רגלו", "ת\"ל", "(ויקרא", "כד,", "כא)", "מכה", "אדם", "ומכה", "בהמה", "מה", "מכה", "בהמה", "לתשלומין", "אף", "מכה", "אדם", "לתשלומין"]
def paragraph9 : List String := ["ואם", "נפשך", "לומר", "הרי", "הוא", "אומר", "(במדבר", "לה,", "לא)", "לא", "תקחו", "כופר", "לנפש", "רוצח", "אשר", "הוא", "רשע", "למות", "לנפש", "רוצח", "אי", "אתה", "לוקח", "כופר", "אבל", "אתה", "לוקח", "כופר", "לראשי", "אברים", "שאין", "חוזרין"]
def paragraph10 : List String := ["הי", "מכה", "אילימא", "(ויקרא", "כד,", "כא)", "מכה", "בהמה", "ישלמנה", "ומכה", "אדם", "יומת", "ההוא", "בקטלא", "כתיב"]
def paragraph11 : List String := ["אלא", "מהכא", "(ויקרא", "כד,", "יח)", "מכה", "נפש", "בהמה", "ישלמנה", "נפש", "תחת", "נפש", "וסמיך", "ליה", "(ויקרא", "כד,", "יט)", "ואיש", "כי", "יתן", "מום", "בעמיתו", "כאשר", "עשה", "כן", "יעשה", "לו", "האי", "לאו", "מכה", "הוא", "הכאה", "הכאה", "קאמרינן", "מה", "הכאה", "האמורה", "בבהמה", "לתשלומין", "אף", "הכאה", "האמורה", "באדם", "לתשלומין"]
def paragraph12 : List String := ["והא", "כתיב", "(ויקרא", "כד,", "יז)", "ואיש", "כי", "יכה", "כל", "נפש", "אדם", "מות", "יומת", "בממון", "ממאי", "דבממון", "אימא", "במיתה", "ממש"]
def paragraph13 : List String := ["לא", "סלקא", "דעתך", "חדא", "דהא", "איתקש", "למכה", "בהמה", "ישלמנה", "ועוד", "כתיב", "בתריה", "כאשר", "יתן", "מום", "באדם", "כן", "ינתן", "בו", "ושמע", "מינה", "ממון"]
def paragraph14 : List String := ["ומאי", "אם", "נפשך", "לומר", "תו", "קא", "קשיא", "לתנא", "מאי", "חזית", "דילפת", "ממכה", "בהמה", "לילף", "ממכה", "אדם"]
def paragraph15 : List String := ["אמרי", "דנין", "ניזקין", "מניזקין", "ואין", "דנין", "ניזקין", "ממיתה", "אדרבה", "דנין", "אדם", "מאדם", "ואין", "דנין", "אדם", "מבהמה"]
def paragraph16 : List String := ["היינו", "דקתני", "אם", "נפשך", "לומר", "הרי", "הוא", "אומר", "לא", "תקחו", "כופר", "לנפש", "רוצח", "אשר", "הוא", "רשע", "למות", "כי", "מות", "יומת", "לנפש", "רוצח", "אי", "אתה", "לוקח", "כופר", "אבל", "אתה", "לוקח", "כופר", "לראשי", "אברים", "שאינן", "חוזרין"]
def paragraph17 : List String := ["והאי", "לא", "תקחו", "כופר", "לנפש", "רוצח", "למעוטי", "ראשי", "אברים", "הוא", "דאתא", "האי", "מבעי", "ליה", "דאמר", "רחמנא", "לא", "תעביד", "ביה", "תרתי", "לא", "תשקול", "מיניה", "ממון", "ותקטליה", "האי", "(דברים", "כה,", "ב)", "מכדי", "רשעתו", "נפקא", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "שתי", "רשעיות"]
def paragraph18 : List String := ["ואכתי", "מבעי", "ליה", "דקאמר", "רחמנא", "לא", "תשקול", "ממון", "ותפטריה", "א\"כ", "לכתוב", "רחמנא", "לא", "תקחו", "כופר", "לאשר", "הוא", "רשע", "למות", "לנפש", "רוצח", "למה", "לי", "ש\"מ", "לנפש", "רוצח", "אי", "אתה", "לוקח", "כופר", "אבל", "אתה", "לוקח", "כופר", "לראשי", "אברים", "שאינן", "חוזרין"]
def paragraph19 : List String := ["וכי", "מאחר", "דכתיב", "לא", "תקחו", "כופר", "מכה", "מכה", "למה", "לי", "אמרי", "אי", "מהאי", "הוה", "אמינא", "אי", "בעי", "עינו", "ניתיב", "ואי", "בעי", "דמי", "עינו", "ניתיב", "קמ\"ל", "מבהמה", "מה", "מכה", "בהמה", "לתשלומין", "אף", "מכה", "אדם", "לתשלומין:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def treatment (related fullyHealed : Bool) (cost : Nat) :=
  if related && !fullyHealed then cost else 0
def subtotal (pain medical days guard shame : Nat) := pain + medical + days * guard + shame
def choices (literal money : Bool) := (literal,money)
def monetaryReading (analogy giving : Bool) := analogy || giving
def sameKind (byInjury animalDamage : Bool) := byInjury == animalDamage
def single (money penalty : Bool) := !(money && penalty)
def noRansom (homicide payment : Bool) := !(homicide && payment)
def options (cashRequired : Bool) := choices (!cashRequired) true

theorem painAndCare (pain cost : Nat) (h : Bool) :
    ((words.drop 0).take 2 = ["צער", "כואו"] ∧
     (words.drop 6).take 3 = ["ואפילו", "על", "ציפורנו"] ∧
     (words.drop 27).take 11 = ["עלה", "בו", "צמחים", "אם", "מחמת", "המכה", "חייב", "שלא", "מחמת", "המכה", "פטור"] ∧
     (words.drop 44).take 6 = ["חייתה", "כל", "צורכה", "אינו", "חייב", "לרפאותו:"]) ∧
    (pain + treatment true false cost = pain + cost ∧ pain + treatment false h cost = pain ∧ pain + treatment true true cost = pain) := by
  refine ⟨by decide, ?_⟩
  simp [treatment]

theorem lostTime (p c d g h : Nat) :
    ((words.drop 50).take 7 = ["שבת", "רואין", "אותו", "כאילו", "הוא", "שומר", "קישואין"] ∧
     (words.drop 64).take 5 = ["בושת", "הכל", "לפי", "המבייש", "והמתבייש:"]) ∧
    (subtotal p c (d+1) g h = subtotal p c d g h + g) := by
  refine ⟨by decide, ?_⟩
  simp [subtotal, Nat.add_mul]; omega

theorem compensation  :
    ((words.drop 74).take 3 = ["עין", "תחת", "עין"] ∧
     (words.drop 113).take 8 = ["מה", "מכה", "בהמה", "לתשלומין", "אף", "מכה", "אדם", "לתשלומין"] ∧
     (words.drop 139).take 6 = ["לנפש", "רוצח", "אי", "אתה", "לוקח", "כופר"]) ∧
    (noRansom true true = false ∧ noRansom false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem reading (a : Bool) :
    ((words.drop 165).take 3 = ["ההוא", "בקטלא", "כתיב"] ∧
     (words.drop 199).take 3 = ["הכאה", "הכאה", "קאמרינן"] ∧
     (words.drop 228).take 3 = ["אימא", "במיתה", "ממש"] ∧
     (words.drop 234).take 6 = ["חדא", "דהא", "איתקש", "למכה", "בהמה", "ישלמנה"] ∧
     (words.drop 247).take 3 = ["כן", "ינתן", "בו"]) ∧
    (monetaryReading a true = true ∧ monetaryReading true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem rivalComparisons (byDamage : Bool) :
    ((words.drop 261).take 5 = ["מאי", "חזית", "דילפת", "ממכה", "בהמה"] ∧
     (words.drop 270).take 3 = ["דנין", "ניזקין", "מניזקין"] ∧
     (words.drop 277).take 4 = ["אדרבה", "דנין", "אדם", "מאדם"] ∧
     (words.drop 305).take 14 = ["לנפש", "רוצח", "אי", "אתה", "לוקח", "כופר", "אבל", "אתה", "לוקח", "כופר", "לראשי", "אברים", "שאינן", "חוזרין"]) ∧
    (sameKind byDamage true ≠ sameKind byDamage false ∧ sameKind byDamage true = byDamage) := by
  refine ⟨by decide, ?_⟩
  cases byDamage <;> decide

theorem twoLimits  :
    ((words.drop 339).take 5 = ["לא", "תשקול", "מיניה", "ממון", "ותקטליה"] ∧
     (words.drop 351).take 4 = ["רשעה", "אחת", "אתה", "מחייבו"] ∧
     (words.drop 365).take 4 = ["לא", "תשקול", "ממון", "ותפטריה"] ∧
     (words.drop 379).take 4 = ["לנפש", "רוצח", "למה", "לי"]) ∧
    (single true true = false ∧ single true false = true ∧ noRansom true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem choice  :
    ((words.drop 413).take 9 = ["אי", "בעי", "עינו", "ניתיב", "ואי", "בעי", "דמי", "עינו", "ניתיב"] ∧
     (words.drop 424).take 8 = ["מה", "מכה", "בהמה", "לתשלומין", "אף", "מכה", "אדם", "לתשלומין:"]) ∧
    (options false = (true,true) ∧ options true = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheValueOfAnInjury
