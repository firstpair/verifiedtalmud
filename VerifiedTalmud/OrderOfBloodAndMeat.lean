import VerifiedTalmud.Catalog
/-! 77b:1–2, 77b:3–4, 77b:5. For a burnt offering use total altar consumption as a possible ground for stringency. For a peace-offering use the two eaters, people and altar. Neither proposed ground would select both cases. Keep Rabbi Eliezer’s eating restriction. Compare allowing the blood rite in the absence of meat with requiring meat, while both rules exclude eating before the blood rite. Fix available blood and no other impediments. The blood rite itself can be performed independently. With meat available, performing it changes permission to eat. -/
namespace Talmud.OrderOfBloodAndMeat
open Catalog

def paragraph1 : List String := ["והני", "תרי", "קראי", "למה", "לי", "חד", "בעולה", "וחד", "בשלמים", "וצריכא", "דאי", "כתב", "רחמנא", "בעולה", "הוה", "אמינא", "עולה", "היא", "דחמירא", "שכן", "כליל", "אבל", "שלמים", "דלא", "חמירי", "אימא", "לא"]
def paragraph2 : List String := ["ואי", "כתב", "רחמנא", "שלמים", "הוה", "אמינא", "אדרבה", "דאית", "בהו", "שתי", "אכילות", "אבל", "עולה", "דלית", "בה", "שתי", "אכילות", "אימא", "לא", "קמ\"ל"]
def paragraph3 : List String := ["ור'", "אליעזר", "נמי", "הכתיב", "והבשר", "תאכל", "אמר", "לך", "ההוא", "מיבעי", "ליה", "שאין", "הבשר", "מותר", "באכילה", "עד", "שיזרק", "הדם"]
def paragraph4 : List String := ["אי", "הכי", "אימא", "כוליה", "להכי", "הוא", "דאתא", "דם", "אע\"פ", "שאין", "שם", "בשר", "מנלן"]
def paragraph5 : List String := ["אמר", "לך", "אם", "כן", "נכתוב", "רחמנא", "הבשר", "תאכל", "והדר", "ודם", "זבחיך", "ישפך", "כדכתיב", "ברישא", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם", "מאי", "שנא", "דאקדמיה", "לדם", "זבחיך", "שמע", "מינה", "דם", "אע\"פ", "שאין", "בשר", "ושמע", "מינה", "שאין", "הבשר", "מותר", "באכילה", "עד", "שיזרק", "הדם"]
def context77ap19 : List String := ["ורבי", "יהושע", "נמי", "הכתיב", "ודם", "זבחיך", "ישפך", "אמר", "לך", "הא", "כתיב", "גביה", "והבשר", "תאכל"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def specialGround (whole dual useWhole : Bool) := if useWhole then whole else dual
def mayCast (requiresMeat meat : Bool) := !requiresMeat || meat
def mayEat (meat castBlood : Bool) := meat && castBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context77ap19.drop 0).take 2 = ["ורבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 48).take 2 = ["אליעזר", "נמי"]) else
  false

theorem twoVerses (g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 16).take 5 = ["עולה", "היא", "דחמירא", "שכן", "כליל"] ∧
     (words.drop 33).take 5 = ["אדרבה", "דאית", "בהו", "שתי", "אכילות"]) ∧
    (specialGround true false g ≠ specialGround false true g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem oneDirection (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 58).take 7 = ["שאין", "הבשר", "מותר", "באכילה", "עד", "שיזרק", "הדם"] ∧
     (words.drop 72).take 6 = ["דם", "אע\"פ", "שאין", "שם", "בשר", "מנלן"]) ∧
    (mayEat m false = false ∧ (mayCast false m ≠ mayCast true m ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem independence (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 99).take 5 = ["מאי", "שנא", "דאקדמיה", "לדם", "זבחיך"] ∧
     (words.drop 104).take 15 = ["שמע", "מינה", "דם", "אע\"פ", "שאין", "בשר", "ושמע", "מינה", "שאין", "הבשר", "מותר", "באכילה", "עד", "שיזרק", "הדם"]) ∧
    (mayCast false m = true ∧ (mayEat m true ≠ mayEat m false ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OrderOfBloodAndMeat
