import VerifiedTalmud.Catalog
/-! 7a:1, 7a:2–3, 7a:4–5, 7a:8. Take the inclusion of gleanings, forgotten sheaves and the field corner as given. Without explicit completion, the broader result depends on whether the comparison extends beyond delay. Explicit addition works under either proposed scope. The bare expression leaves two readings, with no resolution supplied. Model who may take the property. The treatments agree for the poor and diverge for the rich, leaving the further analogy open. For the intended use of a room, an incomplete declaration matters only on the branch where designation itself is effective. -/
namespace Talmud.IncompleteCharityDeclarations
open Catalog

def paragraph1 : List String := ["(דברים", "כג", "כב)", "מעמך", "זה", "לקט", "שכחה", "ופאה"]
def paragraph2 : List String := ["יש", "יד", "לצדקה", "או", "אין", "יד", "לצדקה", "היכי", "דמי", "אילימא", "דאמר", "הדין", "זוזא", "לצדקה", "והדין", "נמי", "ההוא", "צדקה", "עצמה", "היא", "אלא", "כגון", "דאמר", "הדין", "ולא", "אמר", "נמי", "מאי", "הדין", "נמי", "צדקה", "קאמר", "או", "דלמא", "[מאי]", "והדין", "(נמי)", "לנפקותא", "בעלמא", "קאמר", "ודבורא", "הוא", "דלא", "אסקיה"]
def paragraph3 : List String := ["מי", "אמרינן", "כיון", "דאיתקש", "לקרבנות", "דכתיב", "(דברים", "כג", "כד)", "בפיך", "זו", "צדקה", "מה", "קרבנות", "יש", "להן", "יד", "אף", "צדקה", "יש", "לה", "יד", "או", "דלמא", "לבל", "תאחר", "הוא", "דאיתקש"]
def paragraph4 : List String := ["יש", "יד", "להפקר", "או", "דלמא", "אין", "יד", "להפקר", "היינו", "צדקה"]
def paragraph5 : List String := ["אם", "תמצא", "לומר", "קאמר", "אם", "תמצא", "לומר", "יש", "יד", "לצדקה", "דאין", "היקש", "למחצה", "הפקר", "מי", "אמרינן", "היינו", "צדקה", "או", "דלמא", "שאני", "צדקה", "דצדקה", "לא", "חזיא", "אלא", "לעניים", "אבל", "הפקר", "בין", "לעניים", "בין", "לעשירים"]
def paragraph8 : List String := ["רבינא", "חדא", "מגו", "חדא", "קמיבעיא", "ליה", "זימון", "מועיל", "או", "אין", "זימון", "מועיל", "את''ל", "יש", "זימון", "יש", "יד", "או", "אין", "יד", "תיבעי", "ליה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph8
def context6bp6 : List String := ["מי", "אמרינן", "כיון", "דאיתקש", "לקרבנות", "מה", "קרבנות", "יש", "להם", "יד", "אף", "פאה", "יש", "לה", "יד", "או", "דלמא", "כי", "איתקש", "לבל", "תאחר", "הוא", "דאיתקש", "והיכא", "איתקש", "דתניא"]
def context7ap8 : List String := ["רבינא", "חדא", "מגו", "חדא", "קמיבעיא", "ליה", "זימון", "מועיל", "או", "אין", "זימון", "מועיל", "את''ל", "יש", "זימון", "יש", "יד", "או", "אין", "יד", "תיבעי", "ליה:"]
def context7ap6 : List String := ["בעי", "רבינא", "יש", "יד", "לבית", "הכסא", "או", "לא", "היכי", "דמי", "אילימא", "דאמר", "הדין", "ביתא", "ליהוי", "בית", "הכסא", "והדין", "נמי", "ההוא", "בית", "הכסא", "נמי", "הוה", "אלא", "כגון", "דאמר", "והדין", "ולא", "אמר", "נמי", "מאי", "הדין", "דאמר", "והדין", "נמי", "בית", "הכסא", "או", "דלמא", "מאי", "והדין", "לתשמישא", "בעלמא", "קאמר"]
def binds (explicitAlso fullComparison : Bool) := explicitAlso || fullComparison
def available (ownerless poor : Bool) := ownerless || poor
def further (designation partialWords : Bool) := designation && partialWords
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context7ap8.drop 0).take 4 = ["רבינא", "חדא", "מגו", "חדא"]) else
  false

theorem fieldCorner (broad : Bool) :
    ((words.drop 3).take 5 = ["מעמך", "זה", "לקט", "שכחה", "ופאה"]) ∧
    (((context6bp6.drop 10).take 5 = ["אף", "פאה", "יש", "לה", "יד"]) ∧ (binds false broad = broad)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases broad <;> decide

theorem twoCoins (full : Bool) :
    ((words.drop 22).take 6 = ["והדין", "נמי", "ההוא", "צדקה", "עצמה", "היא"] ∧
     (words.drop 74).take 6 = ["או", "דלמא", "לבל", "תאחר", "הוא", "דאיתקש"]) ∧
    (binds true full = true ∧ binds false full = full) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

theorem ownerless  :
    ((words.drop 80).take 3 = ["יש", "יד", "להפקר"] ∧
     (words.drop 117).take 6 = ["אבל", "הפקר", "בין", "לעניים", "בין", "לעשירים"]) ∧
    (available false true = available true true ∧ available true false ≠ available false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem nestedQuestions (wordsWork : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 129).take 6 = ["זימון", "מועיל", "או", "אין", "זימון", "מועיל"]) ∧
    (((context7ap6.drop 2).take 6 = ["יש", "יד", "לבית", "הכסא", "או", "לא"]) ∧ (further false wordsWork = false ∧ further true wordsWork = wordsWork)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases wordsWork <;> decide

end Talmud.IncompleteCharityDeclarations
