import VerifiedTalmud.Catalog
/-! 120b:3–5, 120b:9–11, 120b:15. Hold the nature of the earlier sources fixed. In this list consecration is the one case brought about by designation. This tests only the stated obstacle. Group teruma and first fruits by the death and fifth objection, and the earlier cases by the automatic prohibition objection. A pair evades these two common-feature objections precisely when drawn from different groups. Rabbi Eliezer takes the scope along with the principle in this account. Rabbi Yehoshua uses the wine and oil restriction of the receiving domain. The difference is exactly the other juices. -/
namespace Talmud.JuiceAndTheChoiceOfAnalogies
open Catalog

def paragraph3 : List String := ["והא", "דתניא", "הטבל", "והחדש", "וההקדש", "והשביעית", "והכלאים", "כולן", "משקין", "היוצאין", "מהן", "כמותן", "מנלן"]
def paragraph4 : List String := ["וכי", "תימא", "ליגמר", "מהנך", "מה", "להנך", "שכן", "איסור", "הבא", "מאליו", "הוו"]
def paragraph5 : List String := ["תינח", "היכא", "דאיסור", "בא", "מאליו", "היכא", "דלאו", "איסור", "הבא", "מאליו", "מנלן"]
def paragraph9 : List String := ["אלא", "גמר", "מתרומה"]
def paragraph10 : List String := ["ותרומה", "גופה", "מנלן", "דאיתקש", "לבכורים", "דאמר", "מר", "(דברים", "יב,", "יז)", "ותרומת", "ידך", "אלו", "בכורים"]
def paragraph11 : List String := ["מה", "לתרומה", "שכן", "חייבין", "עליה", "מיתה", "וחומש"]
def paragraph15 : List String := ["במאי", "פליגי", "בדון", "מינה", "ומינה", "ובדון", "מינה", "ואוקי", "באתרה", "קמיפלגי"]
def context120bp16 : List String := ["דר'", "אליעזר", "סבר", "דון", "מינה", "ומינה", "מה", "בכורים", "משקין", "היוצא", "מהן", "כמותן", "אף", "תרומה", "נמי", "משקין", "היוצא", "מהן", "כמותן", "ומינה", "מה", "בכורים", "אפי'", "שאר", "מינין", "אף", "תרומה", "נמי", "אפילו", "שאר", "מינין"]
def context120bp17 : List String := ["ורבי", "יהושע", "סבר", "דון", "מינה", "מה", "בכורים", "משקין", "היוצאין", "מהן", "כמותן", "אף", "תרומה", "משקין", "היוצאין", "מהן", "כמותן", "ואוקי", "באתרה", "מה", "משקין", "דקדשים", "בתרומה", "תירוש", "ויצהר", "אין", "מידי", "אחרינא", "לא", "אף", "משקין", "היוצאין", "מהן", "כמותן", "תירוש", "ויצהר", "אין", "מידי", "אחרינא", "לא"]
def context120bp12 : List String := ["אלא", "גמר", "מתרוייהו", "מתרומה", "ובכורים", "מה", "לתרומה", "ובכורים", "שכן", "חייבין", "עליהם", "מיתה", "וחומש"]
def context120bp13 : List String := ["אלא", "אתיא", "מתרומה", "וחד", "מהנך", "או", "מבכורים", "וחד", "מהנך"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph15

inductive Produce where
  | untithed | newCrop | sacred | seventh | mixed
  deriving DecidableEq
open Produce
def automatic (p : Produce) := p != sacred
def starts (automaticSource automaticTarget : Bool) := !automaticSource || automaticTarget
def pairWorks (earlierA earlierB : Bool) := (earlierA || earlierB) && !(earlierA && earlierB)
def liquid (copyScope wineOil : Bool) := copyScope || wineOil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context120bp16.drop 0).take 3 = ["דר'", "אליעזר", "סבר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context120bp17.drop 0).take 3 = ["ורבי", "יהושע", "סבר"]) else
  false

theorem designation (p : Produce) :
    ((words.drop 2).take 5 = ["הטבל", "והחדש", "וההקדש", "והשביעית", "והכלאים"] ∧
     (words.drop 19).take 5 = ["שכן", "איסור", "הבא", "מאליו", "הוו"] ∧
     (words.drop 29).take 6 = ["היכא", "דלאו", "איסור", "הבא", "מאליו", "מנלן"]) ∧
    (starts true (automatic p) = false ↔ p = sacred) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem mixedSources (a b : Bool) :
    ((context120bp12.drop 8).take 5 = ["שכן", "חייבין", "עליהם", "מיתה", "וחומש"] ∧
     (context120bp13.drop 2).take 7 = ["מתרומה", "וחד", "מהנך", "או", "מבכורים", "וחד", "מהנך"] ∧
     (words.drop 35).take 3 = ["אלא", "גמר", "מתרומה"] ∧
     (words.drop 41).take 2 = ["דאיתקש", "לבכורים"] ∧
     (words.drop 52).take 7 = ["מה", "לתרומה", "שכן", "חייבין", "עליה", "מיתה", "וחומש"]) ∧
    (pairWorks a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem scope (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context120bp17.drop 23).take 6 = ["תירוש", "ויצהר", "אין", "מידי", "אחרינא", "לא"] ∧
     (words.drop 61).take 7 = ["בדון", "מינה", "ומינה", "ובדון", "מינה", "ואוקי", "באתרה"]) ∧
    (liquid true w ≠ liquid false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.JuiceAndTheChoiceOfAnalogies
