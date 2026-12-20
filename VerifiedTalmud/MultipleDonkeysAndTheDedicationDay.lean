import VerifiedTalmud.Catalog
/-! 4b:8, 4b:21. Rabbi Ḥanina’s rule and Abaye’s counting argument face an equal-numbers objection. A positive supply suffices on both readings if numbers match. They differ only when demand exceeds that supply, motivating the textual argument. In the second version of Reish Lakish’s challenge to Rabbi Yoḥanan, let the Tabernacle’s erection be the first eligible day for the stated obligations. This reading excludes earlier private altars while including later days, unlike a single-day reading. -/
namespace Talmud.MultipleDonkeysAndTheDedicationDay
open Catalog

def paragraph8 : List String := ["דילמא", "אפילו", "הכי", "פשוטים", "דלוים", "הוו", "קיימי", "לבהדי", "בכורי", "ישראל", "אמר", "קרא", "(במדבר", "ג,", "מה)", "ואת", "בהמת", "הלוים", "תחת", "בהמתם", "בהמה", "אחת", "תחת", "בהמות", "הרבה"]
def paragraph21 : List String := ["ומאי", "קמשמע", "לן", "מאותו", "היום", "אין", "מעיקרא", "לא", "אלמא", "חובות", "בבמה", "לא", "קרוב"]
def context4bp6 : List String := ["אמר", "ר'", "חנינא", "שה", "אחד", "של", "בן", "לוי", "פטר", "כמה", "פטרי", "חמורים", "מישראל", "אמר", "אביי", "תדע", "שהרי", "מנה", "הכתוב", "עודפים", "באדם", "ולא", "מנה", "עודפין", "בבהמה"]
def context4bp20 : List String := ["איכא", "דאמרי", "איתיביה", "ריש", "לקיש", "לר'", "יוחנן", "אותו", "היום", "שהוקם", "המשכן", "קרבו", "להם", "ישראל", "נדרים", "ונדבות", "חטאות", "ואשמות", "בכורות", "ומעשרות", "אותו", "היום", "אין", "מיכן", "ואילך", "לא", "אימא", "מאותו", "היום", "ואילך"]
def context4bp9 : List String := ["ואימא", "(יונה", "ד,", "יא)", "בהמה", "רבה", "א\"כ", "ליכתוב", "קרא", "או", "בהמה", "תחת", "בהמה", "או", "בהמתם", "תחת", "בהמתם", "מאי", "בהמת", "תחת", "בהמתם", "ש\"מ", "חד", "פטר", "טובא"]
def context4bp10 : List String := ["אמר", "רבא", "אף", "אנן", "נמי", "תנינא", "ופודה", "בו", "פעמים", "הרבה", "ור'", "חנינא", "טעמא", "דמתני'", "מפרש", "והכי", "קאמר", "מאי", "טעמא", "פודה", "בו", "פעמים", "הרבה", "משום", "דשה", "אחד", "של", "בן", "לוי", "פוטר", "כמה", "פטרי", "חמורים", "של", "ישראל"]
def words : List String := paragraph8 ++ paragraph21

def enoughAnimals (repeatable : Bool) (available needed : Nat) :=
  needed ≤ available ∨ (repeatable = true ∧ 0 < available)
def eligible (start day : Nat) := start ≤ day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context4bp6.drop 2).take 1 = ["חנינא"]) else
  if p = «abaye» then decide ((context4bp6.drop 13).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context4bp20.drop 3).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context4bp20.drop 6).take 1 = ["יוחנן"]) else
  false

theorem numbers (s n : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «abaye» = true ∧
     (context4bp9.drop 4).take 2 = ["בהמה", "רבה"] ∧
     (context4bp10.drop 6).take 4 = ["ופודה", "בו", "פעמים", "הרבה"] ∧
     (words.drop 3).take 7 = ["פשוטים", "דלוים", "הוו", "קיימי", "לבהדי", "בכורי", "ישראל"] ∧
     (words.drop 20).take 5 = ["בהמה", "אחת", "תחת", "בהמות", "הרבה"]) ∧
    ((enoughAnimals true s n ∧ ¬enoughAnimals false s n) ↔ 0 < s ∧ s < n) := by
  refine ⟨by decide, ?_⟩
  simp [enoughAnimals]
  omega

theorem fromThatDay (start day : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 5 = ["מאותו", "היום", "אין", "מעיקרא", "לא"] ∧
     (words.drop 34).take 4 = ["חובות", "בבמה", "לא", "קרוב"]) ∧
    ((eligible start day ∧ day ≠ start ↔ start < day) ∧ (¬eligible start day ↔ day < start)) := by
  refine ⟨by decide, ?_⟩
  unfold eligible
  omega

end Talmud.MultipleDonkeysAndTheDedicationDay
