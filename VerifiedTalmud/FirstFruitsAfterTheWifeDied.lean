import VerifiedTalmud.Catalog
/-! 47b:11–14. The flag marks that the one who took the fruit also brings it. He brings and recites, as he both took and brought the fruit. When the taking and the bringing are done by different people, the fruit is brought but the declaration is not recited. -/
namespace Talmud.FirstFruitsAfterTheWifeDied
open Catalog

def paragraph11 : List String := ["ואיכא", "דאמרי", "איתיביה", "ר\"ש", "בן", "לקיש", "לר'", "יוחנן", "ולביתך", "מלמד", "שאדם", "מביא", "ביכורי", "אשתו", "וקורא", "התם", "הוא", "דכתיב", "ולביתך", "אבל", "בעלמא", "לא", "אמר", "ליה", "טעמא", "דידי", "נמי", "מהכא", "קאמינא"]
def paragraph12 : List String := ["איתיביה", "היה", "בא", "בדרך", "וביכורי", "אשתו", "בידו", "ושמע", "שמתה", "אשתו", "מביא", "וקורא", "מתה", "אין", "לא", "מתה", "לא"]
def paragraph13 : List String := ["ה\"ה", "דאע\"ג", "דלא", "מתה", "ומתה", "אצטריכא", "ליה", "סד\"א", "ליגזור", "משום", "דרבי", "יוסי", "בר", "חנינא"]
def paragraph14 : List String := ["דאמר", "ר'", "יוסי", "בר", "חנינא", "בצרן", "ושגרן", "ביד", "שליח", "ומת", "שליח", "בדרך", "מביא", "ואינו", "קורא", "שנאמר", "(דברים", "כו,", "ב)", "ולקחת", "והבאת", "עד", "שתהא", "לקיחה", "והבאה", "באחד", "קמ\"ל"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev recites (sameCarrier : Bool) : Bool := sameCarrier
abbrev brings (sameCarrier : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 57).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 36).take 5 = ["ושמע", "שמתה", "אשתו", "מביא", "וקורא"]) ∧
    (brings true = true ∧ recites true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 69).take 6 = ["ומת", "שליח", "בדרך", "מביא", "ואינו", "קורא"]) ∧
    (brings false = true ∧ recites false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstFruitsAfterTheWifeDied
