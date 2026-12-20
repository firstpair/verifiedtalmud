import VerifiedTalmud.Catalog
/-! 53a:1, 53a:2, 53a:10, 53a:11. Following the distinction made for Rabbi Akiva, separate the applicability of sanctification from actually offering the animal. In the stated matching year and class, consecrated stock is excluded regardless of location and Temple period. Treat sheep and goats as a single flock category under the final wording. The year condition remains independent and prevents pooling different years even within that category. Rabba points to the consequences for dedicated property in the absence of the Temple. Model only the upstream decision. Refraining prevents the status exactly where a voluntary declaration is needed. Holding the qualifying ownership and birth conditions fixed, the status arises at birth. Omitting a declaration cannot prevent it. The subsequent question and Rav Yehuda’s cited ruling concern other changes before birth. -/
namespace Talmud.WhichAnimalsCombineForTheTithe
open Catalog

def paragraph1 : List String := ["מתני׳", "מעשר", "בהמה", "נוהג", "בארץ", "ובחוצה", "לארץ", "בפני", "הבית", "ושלא", "בפני", "הבית", "בחולין", "אבל", "לא", "במוקדשים", "ונוהג", "בבקר", "ובצאן", "ואין", "מתעשרין", "מזה", "על", "זה", "בכבשים", "ובעזים", "ומתעשרין", "מזה", "על", "זה"]
def paragraph2 : List String := ["בחדש", "ובישן", "ואינן", "מתעשרין", "מזה", "על", "זה", "שהיה", "בדין", "ומה", "אם", "החדש", "והישן", "שאינן", "כלאים", "זה", "בזה", "אינם", "מתעשרין", "מזה", "על", "זה", "כבשים", "ועזים", "שהן", "כלאים", "זה", "בזה", "אינו", "דין", "שלא", "יהו", "מתעשרין", "מזה", "על", "זה", "ת\"ל", "(ויקרא", "כז,", "לב)", "וצאן", "משמע", "כל", "צאן", "אחד:"]
def paragraph10 : List String := ["ואם", "הקדיש", "והעריך", "והחרים", "בהמה", "תיעקר", "פירות", "כסות", "וכלים", "ירקבו", "מעות", "וכלי", "מתכות", "יוליך", "לים", "המלח", "ואיזהו", "עיקור", "נועל", "דלת", "בפניה", "והיא", "מתה", "מאיליה"]
def paragraph11 : List String := ["אי", "הכי", "בכור", "נמי", "לא", "ליקדש", "בכור", "בדידן", "תליא", "מילתא", "ברחם", "קדוש", "הכי", "קאמר", "ליקנינהו", "לאודנייהו", "לעובדי", "כוכבים", "דלא", "ליקדש", "מעיקרא"]
def context53ap5 : List String := ["אפי'", "תימא", "ר'", "עקיבא", "כאן", "ליקרב", "כאן", "ליקדש", "דיקא", "נמי", "דקא", "נסיב", "לה", "תלמודא", "והבאתם", "שמה", "שמע", "מינה"]
def context53ap9 : List String := ["אלא", "אמר", "רבה", "משום", "תקלה", "ומנא", "תימרא", "דחיישינן", "לתקלה", "דתנן", "אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]
def context53bp1 : List String := ["אפשר", "כדרב", "יהודה", "דאמר", "רב", "יהודה", "מותר", "לו", "לאדם", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם", "הכא", "נמי", "אפשר", "דשדי", "ביה", "מומא", "מעיקרא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph10 ++ paragraph11

def joinFlock (bothCommon sameYear bothHerdOrBothFlock : Bool) :=
  bothCommon && sameYear && bothHerdOrBothFlock
def begins (automatic setApart : Bool) := automatic || setApart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context53ap5.drop 3).take 1 = ["עקיבא"]) else
  if p = «rabbah-b-nachmani» then decide ((context53ap9.drop 1).take 2 = ["אמר", "רבה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context53bp1.drop 3).take 3 = ["דאמר", "רב", "יהודה"]) else
  false

theorem scope (common year sameClass : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 8 = ["בארץ", "ובחוצה", "לארץ", "בפני", "הבית", "ושלא", "בפני", "הבית"] ∧
     (words.drop 12).take 4 = ["בחולין", "אבל", "לא", "במוקדשים"]) ∧
    (joinFlock common true true = common ∧ joinFlock false year sameClass = false) := by
  refine ⟨by decide, ?_⟩
  cases common <;> cases year <;> cases sameClass <;> decide

theorem groups (year : Bool) :
    ((words.drop 30).take 7 = ["בחדש", "ובישן", "ואינן", "מתעשרין", "מזה", "על", "זה"] ∧
     (words.drop 70).take 5 = ["וצאן", "משמע", "כל", "צאן", "אחד:"]) ∧
    (joinFlock true year true ≠ joinFlock true year false ↔ year = true) := by
  refine ⟨by decide, ?_⟩
  cases year <;> decide

theorem avoidance (automatic : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context53ap9.drop 10).take 8 = ["אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"] ∧
     (words.drop 75).take 4 = ["ואם", "הקדיש", "והעריך", "והחרים"] ∧
     (words.drop 81).take 4 = ["פירות", "כסות", "וכלים", "ירקבו"]) ∧
    (begins automatic true ≠ begins automatic false ↔ automatic = false) := by
  refine ⟨by decide, ?_⟩
  cases automatic <;> decide

theorem birth (declare : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 105).take 6 = ["בכור", "בדידן", "תליא", "מילתא", "ברחם", "קדוש"] ∧
     (words.drop 117).take 3 = ["דלא", "ליקדש", "מעיקרא"]) ∧
    (begins true declare = true ∧ begins false declare = declare) := by
  refine ⟨by decide, ?_⟩
  cases declare <;> decide

end Talmud.WhichAnimalsCombineForTheTithe
