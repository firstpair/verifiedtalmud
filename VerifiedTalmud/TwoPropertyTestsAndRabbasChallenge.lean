import VerifiedTalmud.Catalog
/-! 38b:1–6. In Ulla’s comparison, definite betrothal fails the initial permission test under Beit Hillel. Definite marriage fails to explain division between heirs. Restrict each choice to definite or doubtful status. Compare the two pairs of subject and time in the challenge. One concerns principal after death, the other produce during life. No allocation of the produce is assumed. -/
namespace Talmud.TwoPropertyTestsAndRabbasChallenge
open Catalog

def paragraph1 : List String := ["זיקת", "נשואה", "עושה", "ספק", "נשואה"]
def paragraph2 : List String := ["זיקת", "ארוסה", "עושה", "ספק", "ארוסה", "דאי", "ס\"ד", "ודאי", "ארוסה", "מודים", "ב\"ה", "שמוכרת", "ונותנת", "וקיים"]
def paragraph3 : List String := ["והתנן", "נפלו", "לה", "נכסים", "משנתארסה", "ב\"ש", "אומרים", "תמכור", "וב\"ה", "אומרים", "לא", "תמכור", "אלו", "ואלו", "מודים", "שאם", "מכרה", "ונתנה", "קיים", "אלא", "ש\"מ", "זיקת", "ארוסה", "עושה", "ספק", "ארוסה"]
def paragraph4 : List String := ["זיקת", "נשואה", "עושה", "ספק", "נשואה", "דאי", "ס\"ד", "ודאי", "נשואה", "ב\"ש", "אומרים", "יחלוקו", "יורשי", "הבעל", "עם", "יורשי", "האב"]
def paragraph5 : List String := ["והתנן", "נפלו", "לה", "נכסים", "משנישאת", "אלו", "ואלו", "מודים", "שאם", "מכרה", "ונתנה", "שהבעל", "מוציא", "מיד", "הלקוחות", "אלא", "שמע", "מינה", "זיקת", "נשואה", "עושה", "ספק", "נשואה"]
def paragraph6 : List String := ["אמר", "ליה", "רבה", "אדמפלגי", "בגופה", "ולאחר", "מיתה", "לפלגו", "בחייה", "ולפירות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev matches1428 (certainBetrothal certainMarriage : Bool) := (!certainBetrothal,!certainMarriage)
abbrev evidence1428 (life principal : Bool) := life != principal

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 87).take 1 = ["רבה"]) else
  false

theorem textualCase (b m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 5 = ["זיקת", "ארוסה", "עושה", "ספק", "ארוסה"] ∧
     (words.drop 27).take 4 = ["וב\"ה", "אומרים", "לא", "תמכור"] ∧
     (words.drop 45).take 9 = ["זיקת", "נשואה", "עושה", "ספק", "נשואה", "דאי", "ס\"ד", "ודאי", "נשואה"] ∧
     (words.drop 73).take 4 = ["שהבעל", "מוציא", "מיד", "הלקוחות"]) ∧
    (matches1428 b m = (true,true) ↔ b = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 85).take 10 = ["אמר", "ליה", "רבה", "אדמפלגי", "בגופה", "ולאחר", "מיתה", "לפלגו", "בחייה", "ולפירות"]) ∧
    (evidence1428 false true = true ∧ evidence1428 true false = true ∧ evidence1428 true true = false ∧ evidence1428 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPropertyTestsAndRabbasChallenge
