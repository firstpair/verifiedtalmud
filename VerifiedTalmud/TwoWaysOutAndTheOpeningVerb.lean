import VerifiedTalmud.Catalog
/-! 2a:2, 2a:3. Use release for ḥalitza and death for death of the relevant man in each relationship. Among the three types the lists agree only on death. This classification abstracts from further family circumstances. The answer links the monetary mode through the repeated language of taking to Abraham’s purchase, described as acquisition. The chain explains this word choice only if both verbal links accompany the monetary item. -/
namespace Talmud.TwoWaysOutAndTheOpeningVerb
open Catalog

def paragraph2 : List String := ["וקונה", "את", "עצמה", "בגט", "ובמיתת", "הבעל", "היבמה", "נקנית", "בביאה", "וקונה", "את", "עצמה", "בחליצה", "ובמיתת", "היבם"]
def paragraph3 : List String := ["גמ׳", "האשה", "נקנית", "מאי", "שנא", "הכא", "דתני", "האשה", "נקנית", "ומ\"ש", "התם", "דתני", "האיש", "מקדש", "משום", "דקא", "בעי", "למתני", "כסף"]
def context2ap1 : List String := ["מתני׳", "האשה", "נקנית", "בשלוש", "דרכים", "וקונה", "את", "עצמה", "בשתי", "דרכים", "נקנית", "בכסף", "בשטר", "ובביאה", "בכסף", "בית", "שמאי", "אומרים", "בדינר", "ובשווה", "דינר", "ובית", "הלל", "אומרים", "בפרוטה", "ובשווה", "פרוטה", "וכמה", "היא", "פרוטה", "אחד", "משמונה", "באיסר", "האיטלקי"]
def context2ap4 : List String := ["וכסף", "מנא", "לן", "גמר", "קיחה", "קיחה", "משדה", "עפרון", "כתיב", "הכא", "(דברים", "כב,יג)", "כי", "יקח", "איש", "אשה", "וכתיב", "התם", "(בראשית", "כג,יג)", "נתתי", "כסף", "השדה", "קח", "ממני"]
def context2ap5 : List String := ["וקיחה", "איקרי", "קניין", "דכתיב", "השדה", "אשר", "קנה", "אברהם"]
def words : List String := paragraph2 ++ paragraph3

inductive ExitMode where
  | bill | death | release
  deriving DecidableEq
open ExitMode
def exits (levir : Bool) : ExitMode → Bool
  | bill => !levir
  | death => true
  | release => levir
def lexicalLink (money taking acquisition : Bool) :=
  money && taking && acquisition

def inPassage (p : Person) : Bool :=
  if p = «efron» then decide ((context2ap4.drop 6).take 2 = ["משדה", "עפרון"]) else
  if p = «abraham» then decide ((context2ap5.drop 6).take 2 = ["קנה", "אברהם"]) else
  false

theorem intersection (e : ExitMode) :
    ((context2ap1.drop 1).take 9 = ["האשה", "נקנית", "בשלוש", "דרכים", "וקונה", "את", "עצמה", "בשתי", "דרכים"] ∧
     (words.drop 0).take 6 = ["וקונה", "את", "עצמה", "בגט", "ובמיתת", "הבעל"] ∧
     (words.drop 9).take 6 = ["וקונה", "את", "עצמה", "בחליצה", "ובמיתת", "היבם"]) ∧
    (exits true e = exits false e ↔ e = death) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem vocabulary (t a : Bool) :
    ((context2ap1.drop 10).take 4 = ["נקנית", "בכסף", "בשטר", "ובביאה"] ∧
     inPassage «efron» = true ∧
     inPassage «abraham» = true ∧
     (context2ap4.drop 4).take 2 = ["קיחה", "קיחה"] ∧
     (context2ap5.drop 0).take 3 = ["וקיחה", "איקרי", "קניין"] ∧
     (words.drop 16).take 2 = ["האשה", "נקנית"] ∧
     (words.drop 27).take 7 = ["האיש", "מקדש", "משום", "דקא", "בעי", "למתני", "כסף"]) ∧
    (lexicalLink true t a ≠ lexicalLink false t a ↔ t = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

end Talmud.TwoWaysOutAndTheOpeningVerb
