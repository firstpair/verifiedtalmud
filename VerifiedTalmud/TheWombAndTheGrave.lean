import VerifiedTalmud.Catalog
/-! 92a:23, 92a:24. The comparison reported by Rabbi Tebi in Rabbi Yoshiya’s name is modeled by a monotone rule from intensity at entry to intensity at emergence. Positivity transfers under that premise. Take the school of Elijah’s reading of Isaiah as a premise for the righteous described here. At every later point the same permanence holds, excluding a later return to dust. -/
namespace Talmud.TheWombAndTheGrave
open Catalog

def paragraph23 : List String := ["והלא", "דברים", "קל", "וחומר", "ומה", "רחם", "שמכניסין", "בו", "בחשאי", "מוציאין", "ממנו", "בקולי", "קולות", "שאול", "שמכניסין", "בו", "בקולות", "אינו", "דין", "שמוציאין", "ממנו", "בקולי", "קולות", "מיכן", "תשובה", "לאומרין", "אין", "תחיית", "המתים", "מן", "התורה"]
def paragraph24 : List String := ["תנא", "דבי", "אליהו", "צדיקים", "שעתיד", "הקדוש", "ברוך", "הוא", "להחיותן", "אינן", "חוזרין", "לעפרן", "שנאמר", "(ישעיהו", "ד,", "ג)", "והיה", "הנשאר", "בציון", "והנותר", "בירושלים", "קדוש", "יאמר", "לו", "כל", "הכתוב", "לחיים", "בירושלים", "מה", "קדוש", "לעולם", "קיים", "אף", "הם", "לעולם", "קיימין"]
def context92ap22 : List String := ["אמר", "ר'", "טבי", "אמר", "ר'", "יאשיה", "מאי", "דכתיב", "(משלי", "ל,", "טז)", "שאול", "ועוצר", "רחם", "ארץ", "לא", "שבעה", "מים", "וכי", "מה", "ענין", "שאול", "אצל", "רחם", "אלא", "לומר", "לך", "מה", "רחם", "מכניס", "ומוציא", "אף", "שאול", "מכניס", "ומוציא"]
def words : List String := paragraph23 ++ paragraph24

def permanentFrom (living : Nat → Prop) (start : Nat) := ∀ t, start ≤ t → living t

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tebi» then decide ((context92ap22.drop 0).take 3 = ["אמר", "ר'", "טבי"]) else
  if p = «rabbi-yoshiah» then decide ((context92ap22.drop 3).take 3 = ["אמר", "ר'", "יאשיה"]) else
  if p = «elijah» then decide ((words.drop 31).take 3 = ["תנא", "דבי", "אליהו"]) else
  if p = «isaiah» then decide ((words.drop 44).take 3 = ["(ישעיהו", "ד,", "ג)"]) else
  false

theorem intensityArgument (quiet loud first second : Nat) :
    (inPassage «rebbi-tebi» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 4).take 9 = ["ומה", "רחם", "שמכניסין", "בו", "בחשאי", "מוציאין", "ממנו", "בקולי", "קולות"] ∧
     (words.drop 13).take 4 = ["שאול", "שמכניסין", "בו", "בקולות"]) ∧
    ((quiet ≤ loud) → 0 < first → (quiet ≤ loud → first ≤ second) → 0 < second) := by
  refine ⟨by decide, ?_⟩
  omega

theorem neverAgain (living : Nat → Prop) (a b : Nat) :
    (inPassage «elijah» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 34).take 9 = ["צדיקים", "שעתיד", "הקדוש", "ברוך", "הוא", "להחיותן", "אינן", "חוזרין", "לעפרן"] ∧
     (words.drop 59).take 8 = ["מה", "קדוש", "לעולם", "קיים", "אף", "הם", "לעולם", "קיימין"]) ∧
    (permanentFrom living a → a ≤ b → permanentFrom living b ∧ ¬ ∃ t, b ≤ t ∧ ¬living t) := by
  refine ⟨by decide, ?_⟩
  intro h hab
  have k : permanentFrom living b := fun t ht => h t (Nat.le_trans hab ht)
  refine ⟨k, ?_⟩
  rintro ⟨t, ht, hn⟩
  exact hn (k t ht)

end Talmud.TheWombAndTheGrave
