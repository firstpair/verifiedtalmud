import VerifiedTalmud.Catalog
/-! 87b:5, 87b:8. Confine the discussion to compensation for lost earnings. Applying Rava son of Rav Ulla’s surplus distinction leaves the daughter the smaller of her needs and the available compensation. The answer distinguishes an outside payment for bodily suffering from both a cost to the father and a painless windfall. Age changes immediate delivery versus setting the sum aside. -/
namespace Talmud.SupportAndCompensationForChildren
open Catalog

def paragraph5 : List String := ["במאי", "אוקימתא", "לקמייתא", "בשאין", "סמוכין", "על", "שלחנו", "אי", "הכי", "אימא", "סיפא", "החובל", "בבתו", "הקטנה", "פטור", "ולא", "עוד", "אלא", "אחרים", "שחבלו", "בה", "חייבין", "ליתן", "לאביה", "לדידה", "בעי", "למיתב", "לה", "דבעיא", "מזוני"]
def paragraph8 : List String := ["במאי", "אוקימתא", "לבתרייתא", "בסמוכין", "על", "שלחנו", "גדולים", "יתן", "להם", "מיד", "קטנים", "יעשה", "להם", "סגולה", "אמאי", "לאביהם", "בעי", "למיתבי"]
def context87bp7 : List String := ["כדאמר", "רבא", "בריה", "דרב", "עולא", "לא", "נצרכה", "אלא", "להעדפה", "ה\"נ", "לא", "נצרכה", "אלא", "להעדפה"]
def context87bp2 : List String := ["איתיביה", "החובל", "בבנו", "גדול", "יתן", "לו", "מיד", "בבנו", "קטן", "יעשה", "לו", "סגולה", "החובל", "בבתו", "קטנה", "פטור", "ולא", "עוד", "אלא", "אחרים", "שחבלו", "בה", "חייבין", "ליתן", "לאביה", "ה\"נ", "בשבת:"]
def context87bp9 : List String := ["אמרי", "כי", "קא", "קפיד", "במידי", "דקא", "חסר", "במידי", "דאתא", "מעלמא", "לא", "קפיד"]
def context87bp10 : List String := ["והא", "מציאה", "דמעלמא", "קאתי", "להו", "וקא", "קפיד", "אמרי", "רווחא", "דקאתי", "להו", "מעלמא", "ולית", "להו", "צערא", "דגופייהו", "בגווה", "קפיד", "אבל", "חבלה", "דאית", "להו", "צערא", "דגופייהו", "ומעלמא", "קאתי", "להו", "לא", "קפיד"]
def words : List String := paragraph5 ++ paragraph8

def excess (lost food : Nat) := lost - food
def retained (outside painful : Bool) := outside && painful

def inPassage (p : Person) : Bool :=
  if p = «rava-bar-ulla» then decide ((context87bp7.drop 1).take 4 = ["רבא", "בריה", "דרב", "עולא"]) else
  false

theorem subsistence (lost needs : Nat) :
    (inPassage «rava-bar-ulla» = true ∧
     (context87bp2.drop 25).take 2 = ["ה\"נ", "בשבת:"] ∧
     (words.drop 21).take 9 = ["חייבין", "ליתן", "לאביה", "לדידה", "בעי", "למיתב", "לה", "דבעיא", "מזוני"]) ∧
    (lost - excess lost needs = min lost needs ∧ (0 < excess lost needs ↔ needs < lost)) := by
  refine ⟨by decide, ?_⟩
  unfold excess
  omega

theorem otherChildren (pain : Bool) :
    ((context87bp9.drop 7).take 5 = ["במידי", "דאתא", "מעלמא", "לא", "קפיד"] ∧
     (context87bp10.drop 18).take 11 = ["אבל", "חבלה", "דאית", "להו", "צערא", "דגופייהו", "ומעלמא", "קאתי", "להו", "לא", "קפיד"] ∧
     (words.drop 36).take 12 = ["גדולים", "יתן", "להם", "מיד", "קטנים", "יעשה", "להם", "סגולה", "אמאי", "לאביהם", "בעי", "למיתבי"]) ∧
    (retained true true = true ∧ retained true false = false ∧ retained false pain = false) := by
  refine ⟨by decide, ?_⟩
  cases pain <;> decide

end Talmud.SupportAndCompensationForChildren
