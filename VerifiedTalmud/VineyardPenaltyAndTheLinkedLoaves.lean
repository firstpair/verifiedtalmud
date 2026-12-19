import VerifiedTalmud.Catalog
/-! 15b:6–8. In testing the comparison to Rav’s answer, isolate the rabbinic penalty from an underlying prohibition. For the other seeds discussed, the penalty attaches to the party who acted, leaving the vineyard owner differently situated. Treat the thanksgiving reading as posing the question even without joint waving. The lamb reading can limit it to items brought together for waving. These flags describe whether the question arises. -/
namespace Talmud.VineyardPenaltyAndTheLinkedLoaves
open Catalog

def paragraph6 : List String := ["ומי", "אמרינן", "ק\"ו", "כי", "האי", "גונא", "והתניא", "מעשה", "באחד", "שזרע", "כרמו", "של", "חבירו", "סמדר", "וכו'", "ואמאי", "לימא", "ק\"ו", "מה", "האוסר", "אינו", "נאסר", "הבא", "לאסור", "ולא", "אסר", "אינו", "דין", "שלא", "יתאסר"]
def paragraph7 : List String := ["הכי", "השתא", "התם", "קנבוס", "ולוף", "אסרה", "תורה", "שאר", "זרעים", "מדרבנן", "הוא", "דאסירי", "האי", "דעבד", "איסורא", "קנסוה", "רבנן", "דלא", "עבד", "איסורא", "לא", "קנסוה", "רבנן", "אבל", "הכא", "לימא", "ק\"ו"]
def paragraph8 : List String := ["מאן", "דמתני", "לה", "אתודה", "כל", "שכן", "אכבשים", "ומאן", "דמתני", "לה", "אכבשים", "כבשים", "הוא", "דהוזקקו", "זה", "לזה", "לתנופה", "אבל", "תודה", "דלא", "הוזקקה", "זה", "לזה", "בתנופה", "לא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def context15bp3 : List String := ["ואיכא", "דמתני", "לה", "אכבשים", "בעא", "מיניה", "רבי", "אלעזר", "מרב", "השוחט", "את", "הכבשים", "לאכול", "כזית", "מהן", "ומלחמן", "מהו"]
def context15bp5 : List String := ["א\"ל", "אף", "בזו", "הלחם", "מפוגל", "והכבשים", "אינן", "מפוגלין", "ואמאי", "לימא", "ק\"ו", "ומה", "המפגל", "אינו", "מתפגל", "הבא", "לפגל", "ולא", "פיגל", "אינו", "דין", "שלא", "יתפגל"]
def penalized (rabbinic transgressed : Bool) := rabbinic && transgressed
def problem (generalized wavedTogether : Bool) := generalized || wavedTogether
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context15bp3.drop 6).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav» then decide ((context15bp3.drop 8).take 1 = ["מרב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["שזרע", "כרמו", "של", "חבירו"] ∧
     (words.drop 19).take 3 = ["האוסר", "אינו", "נאסר"] ∧
     (words.drop 37).take 3 = ["שאר", "זרעים", "מדרבנן"] ∧
     (words.drop 47).take 6 = ["דלא", "עבד", "איסורא", "לא", "קנסוה", "רבנן"]) ∧
    (((context15bp5.drop 3).take 5 = ["הלחם", "מפוגל", "והכבשים", "אינן", "מפוגלין"]) ∧ (penalized r true ≠ penalized r false ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 57).take 4 = ["מאן", "דמתני", "לה", "אתודה"] ∧
     (words.drop 70).take 4 = ["דהוזקקו", "זה", "לזה", "לתנופה"] ∧
     (words.drop 74).take 2 = ["אבל", "תודה"]) ∧
    (problem true w ≠ problem false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.VineyardPenaltyAndTheLinkedLoaves
