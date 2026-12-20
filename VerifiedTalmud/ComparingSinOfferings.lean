import VerifiedTalmud.Catalog
/-! 8a:5–7, 8a:10–11, 8a:12. Rabbi Yona’s reading of the nazirite’s offering extends the kind designation. The next demand concerns the owner and motivates Rav Huna son of Rav Yehoshua’s reading of the possessive form. For the meal offering and libation, add nighttime and the following day to the previously allowed occasion. This answer still leaves Ravina’s question about the burnt offering. Track one objection per direction. The nazirite case has other blood offerings and the forbidden-fat case carries the stated severe penalty. A pair of objections blocks both transfers. -/
namespace Talmud.ComparingSinOfferings
open Catalog

def paragraph5 : List String := ["אשכחן", "מצוה", "בשנוי", "קדש", "וזריקה", "בשנוי", "בעלים", "בין", "למצוה", "בין", "לעכב", "לעכב", "בכל", "עבודות", "בשנוי", "קדש", "ובשאר", "עבודות", "בשנוי", "בעלים", "בין", "למצוה", "בין", "לעכב", "מנלן"]
def paragraph6 : List String := ["אמר", "ר'", "יונה", "אתיא", "מחטאת", "נזיר", "דכתיב", "(במדבר", "ו,", "טז)", "והקריב", "הכהן", "לפני", "ה'", "ועשה", "את", "חטאתו", "ואת", "עולתו", "שיהו", "כל", "עשיותיו", "לשם", "חטאת"]
def paragraph7 : List String := ["אשכחן", "שנוי", "קדש", "שנוי", "בעלים", "מנלן", "(אם", "אינו", "ענין", "לשנוי", "קדש", "תניהו", "ענין", "לשנוי", "בעלים", "אשכחן", "למצוה", "לעכב", "מנלן)"]
def paragraph10 : List String := ["ולרבינא", "מנחת", "מנחתו", "נסך", "נסכו", "מאי", "דרשת", "בהו"]
def paragraph11 : List String := ["ההוא", "מבעי", "ליה", "מנחתם", "ונסכיהם", "בלילה", "מנחתם", "ונסכיהם", "אפי'", "למחר", "אלא", "עולת", "עולתו", "מאי", "דרשת", "בהו"]
def paragraph12 : List String := ["ותו", "מי", "גמרי", "מהדדי", "חטאת", "חלב", "מחטאת", "נזיר", "לא", "גמרה", "שכן", "יש", "עמה", "דמים", "אחרים", "חטאת", "נזיר", "מחטאת", "חלב", "לא", "גמרה", "שכן", "כרת"]
def context8ap8 : List String := ["אמר", "רב", "הונא", "[בריה", "דר\"י]", "חטאת", "חטאתו"]
def context8ap9 : List String := ["מתקיף", "לה", "רבינא", "אלא", "מעתה", "עולת", "עולתו", "מאי", "דרשת", "ביה"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12

def designation (kind owner : Bool) := kind && owner
def analogies (accompanied severe : Bool) := (!accompanied, !severe)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 27).take 1 = ["יונה"]) else
  if p = «ravina-(i)» then decide ((words.drop 68).take 1 = ["ולרבינא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context8ap8.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem twoRequirements (k o : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context8ap8.drop 5).take 2 = ["חטאת", "חטאתו"] ∧
     (words.drop 16).take 4 = ["ובשאר", "עבודות", "בשנוי", "בעלים"] ∧
     (words.drop 44).take 5 = ["שיהו", "כל", "עשיותיו", "לשם", "חטאת"] ∧
     (words.drop 52).take 3 = ["שנוי", "בעלים", "מנלן"]) ∧
    (designation k o ≠ k ↔ k = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem delayedAccompaniments (regular night tomorrow : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (context8ap9.drop 5).take 2 = ["עולת", "עולתו"] ∧
     (words.drop 69).take 4 = ["מנחת", "מנחתו", "נסך", "נסכו"] ∧
     (words.drop 79).take 3 = ["מנחתם", "ונסכיהם", "בלילה"] ∧
     (words.drop 86).take 3 = ["אלא", "עולת", "עולתו"]) ∧
    ((regular || night || tomorrow) ≠ regular ↔ regular = false ∧ (night = true ∨ tomorrow = true)) := by
  refine ⟨by decide, ?_⟩
  cases regular <;> cases night <;> cases tomorrow <;> decide

theorem obstructionsInBothDirections (a k : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 102).take 5 = ["שכן", "יש", "עמה", "דמים", "אחרים"] ∧
     (words.drop 113).take 2 = ["שכן", "כרת"]) ∧
    (analogies a k = (false, false) ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.ComparingSinOfferings
