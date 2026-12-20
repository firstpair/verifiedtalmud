import VerifiedTalmud.Catalog
/-! 69b:3, 69b:4. Use the existence of an admissible ordering only as a necessary test in Rabba’s argument. Distinguish a simultaneous pair from a conditional formula in the preceding discussion. Rabba asks whether an express time limit supplies the unstated opposite act. Compare both readings of the words, without inferring the legal effect of a delayed annulment. -/
namespace Talmud.OneMomentOrTwoDays
open Catalog

def paragraph3 : List String := ["בעי", "רבה", "קיים", "ומופר", "ליכי", "בבת", "אחת", "מהו", "ת\"ש", "דאמר", "רבה", "כל", "דבר", "שאינו", "בזה", "אחר", "זה", "אפי'", "בבת", "אחת", "אינו"]
def paragraph4 : List String := ["בעי", "רבה", "קיים", "ליכי", "היום", "מהו", "מי", "אמרינן", "כמאן", "דאמר", "לה", "מופר", "ליכי", "למחר", "או", "דלמא", "הא", "לא", "אמר", "לה"]
def context69bp2 : List String := ["ואפילו", "רבי", "מאיר", "לא", "קאמר", "דלא", "אמר", "לא", "תיחול", "זו", "אלא", "אם", "כן", "חלה", "זו", "אבל", "הכא", "דאמר", "לא", "תיחול", "הקמה", "אלא", "אם", "כן", "חלה", "הפרה", "ר\"מ", "נמי", "מודה", "דהפרה", "חלה"]
def context70ap1 : List String := ["את\"ל", "הא", "לא", "אמר", "לה", "אמר", "לה", "מופר", "ליכי", "למחר", "מהו", "מי", "אמרינן", "למחר", "לא", "מצי", "מיפר", "דהא", "קיימיה", "לנדריה", "היום", "או", "דלמא", "כיון", "דלא", "אמר", "לה", "קיים", "ליכי", "היום", "כי", "קאמר", "לה", "מופר", "ליכי", "למחר", "מהיום", "קאמר"]
def words : List String := paragraph3 ++ paragraph4

def together (firstOrder reverseOrder : Bool) := firstOrder || reverseOrder
def supplied (explicitWord impliedTerm : Bool) := explicitWord || impliedTerm

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["בעי", "רבה"]) else
  false

theorem orders (a b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context69bp2.drop 18).take 8 = ["לא", "תיחול", "הקמה", "אלא", "אם", "כן", "חלה", "הפרה"] ∧
     (words.drop 2).take 5 = ["קיים", "ומופר", "ליכי", "בבת", "אחת"] ∧
     (words.drop 11).take 10 = ["כל", "דבר", "שאינו", "בזה", "אחר", "זה", "אפי'", "בבת", "אחת", "אינו"]) ∧
    (together a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem tomorrow (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context70ap1.drop 1).take 4 = ["הא", "לא", "אמר", "לה"] ∧
     (words.drop 23).take 4 = ["קיים", "ליכי", "היום", "מהו"] ∧
     (words.drop 32).take 3 = ["מופר", "ליכי", "למחר"]) ∧
    (supplied e true ≠ supplied e false ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OneMomentOrTwoDays
