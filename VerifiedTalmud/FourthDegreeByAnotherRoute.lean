import VerifiedTalmud.Catalog
/-! 29b:18. Test the response to the suggestion that Rabbi Yosei follows Abba Shaul. The alternative argument requires the premise about food from one who immersed that day and a valid further comparison. Use ability to disqualify ordinary food as the ordering feature. Assume the capacity to produce the fourth degree in sacred food is monotone with respect to this order. This is the proposed argument under Abba Shaul’s view. -/
namespace Talmud.FourthDegreeByAnotherRoute
open Catalog

def words : List String := ["ומה", "אוכל", "הבא", "מחמת", "טבול", "יום", "דטבול", "יום", "גופיה", "מותר", "בחולין", "אמרת", "עושה", "רביעי", "בקודש", "אוכל"]
def context29bp16 : List String := ["מתקיף", "לה", "רב", "פפא", "ממאי", "דר'", "יוסי", "כרבנן", "סבירא", "ליה", "דילמא", "כאבא", "שאול", "ס\"ל", "דאמר", "לטמא", "שנים", "ולפסול", "אחד"]
def context29bp17 : List String := ["אי", "סלקא", "דעתך", "כאבא", "שאול", "ס\"ל", "לייתיה", "לרביעי", "בקודש", "מאוכל", "שבא", "מחמת", "טבול", "יום"]
def context30ap1 : List String := ["שלישי", "הבא", "מחמת", "שני", "דשני", "גופיה", "אסור", "בחולין", "אינו", "דין", "שעושה", "רביעי", "בקודש"]


def route (sourceAllows further : Bool) := sourceAllows && further

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context29bp16.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context29bp16.drop 5).take 2 = ["דר'", "יוסי"]) else
  if p = «abba-shaul» then decide ((context29bp16.drop 11).take 2 = ["כאבא", "שאול"]) else
  false

theorem whyAnAlternativeExists (a f : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-shaul» = true ∧
     (context29bp17.drop 6).take 8 = ["לייתיה", "לרביעי", "בקודש", "מאוכל", "שבא", "מחמת", "טבול", "יום"] ∧
     (words.drop 0).take 6 = ["ומה", "אוכל", "הבא", "מחמת", "טבול", "יום"] ∧
     (words.drop 11).take 4 = ["אמרת", "עושה", "רביעי", "בקודש"]) ∧
    (route a f ≠ route false f ↔ a = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem stepInSeverity (reaches : Nat → Prop) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «abba-shaul» = true ∧
     (context30ap1.drop 0).take 4 = ["שלישי", "הבא", "מחמת", "שני"] ∧
     (context30ap1.drop 8).take 5 = ["אינו", "דין", "שעושה", "רביעי", "בקודש"] ∧
     (words.drop 6).take 5 = ["דטבול", "יום", "גופיה", "מותר", "בחולין"]) ∧
    ((∀ x y, x ≤ y → reaches x → reaches y) → reaches 0 → reaches 1) := by
  refine ⟨by decide, ?_⟩
  intro h h0
  exact h 0 1 (by decide) h0

end Talmud.FourthDegreeByAnotherRoute
