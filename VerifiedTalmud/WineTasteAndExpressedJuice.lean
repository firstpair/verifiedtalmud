import VerifiedTalmud.Catalog
/-! 52b:4, 52b:5, 52b:9, 52b:10. Compare a general vow with the formula about this wine entering a dish. For this pair of cases, both identification and perceptible flavor are required. In Rami bar Ḥama’s question as refined below, compare two readings, each treating designation as sufficient. They agree on both stated examples and differ only with tasting alone. Rava’s proposed inference treats omission as permission. Project both evaluations of liquid to the two mentioned rulings. Both give the same text even with both listed items prohibited. Hold the two listed permissions fixed. Neither clause reports the liquid ruling. The later distinction about liquid already extracted illustrates another variable that the list does not test. -/
namespace Talmud.WineTasteAndExpressedJuice
open Catalog

def paragraph4 : List String := ["הנודר", "מן", "היין", "מותר", "בתבשיל", "שיש", "בו", "טעם", "יין", "אמר", "קונם", "יין", "זה", "שאיני", "טועם", "ונפל", "לתוך", "התבשיל", "אם", "יש", "בו", "טעם", "יין", "הרי", "זה", "אסור:"]
def paragraph5 : List String := ["מתני׳", "הנודר", "מן", "הענבים", "מותר", "ביין", "מן", "הזיתים", "מותר", "בשמן", "אמר", "קונם", "זיתים", "וענבים", "אלו", "שאיני", "טועם", "אסור", "בהן", "וביוצא", "מהן:"]
def paragraph9 : List String := ["ה\"ה", "דאפי'", "ביוצא", "מהן", "אסור", "והא", "עדיפא", "ליה", "לאשמועינן", "דחילופיהן", "כגידוליהן", "דמי"]
def paragraph10 : List String := ["ת\"ש", "שאיני", "אוכל", "ושאיני", "טועם", "מותר", "בחילופיהן", "ובגידוליהן", "הא", "היוצא", "מהן", "אסור", "איידי", "דלא", "נסיב", "ברישא", "יוצא", "מהן", "לא", "נסיב", "נמי", "בסיפא", "יוצא", "מהן"]
def context52bp6 : List String := ["גמ׳", "בעי", "רמי", "בר", "חמא", "אלו", "דוקא", "או", "שאיני", "טועם", "דוקא"]
def context52bp8 : List String := ["אמר", "רבא", "ת\"ש", "קונם", "פירות", "האלו", "עלי", "קונם", "הן", "לפי", "אסור", "בחילופיהן", "ובגידוליהן", "הא", "ביוצא", "מהן", "מותר"]
def context52bp12 : List String := ["באלו", "לא", "קא", "מיבעיא", "לן", "דדוקא", "הוא", "כי", "מיבעיא", "לן", "בשאיני", "טועם", "דוקא", "או", "לאו", "דוקא"]
def context52bp14 : List String := ["אמר", "רבא", "וכבר", "יצא", "מהן:"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph10

def extendsProduct (specific tasting broad : Bool) := specific || (tasting && broad)
def mentioned (replacement growth _liquid : Bool) := (replacement,growth)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context52bp6.drop 1).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((context52bp8.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem mixture (i f : Bool) :
    ((words.drop 0).take 9 = ["הנודר", "מן", "היין", "מותר", "בתבשיל", "שיש", "בו", "טעם", "יין"] ∧
     (words.drop 18).take 8 = ["אם", "יש", "בו", "טעם", "יין", "הרי", "זה", "אסור:"]) ∧
    ((i && f) ≠ false ↔ i = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

theorem pressed (s t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (context52bp12.drop 7).take 9 = ["כי", "מיבעיא", "לן", "בשאיני", "טועם", "דוקא", "או", "לאו", "דוקא"] ∧
     (words.drop 28).take 8 = ["מן", "הענבים", "מותר", "ביין", "מן", "הזיתים", "מותר", "בשמן"] ∧
     (words.drop 38).take 5 = ["זיתים", "וענבים", "אלו", "שאיני", "טועם"]) ∧
    (extendsProduct s t true ≠ extendsProduct s t false ↔ s = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem firstSilence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 52).take 7 = ["והא", "עדיפא", "ליה", "לאשמועינן", "דחילופיהן", "כגידוליהן", "דמי"]) ∧
    (mentioned true true b = mentioned true true (!b) ∧ b ≠ (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem parallelSilence (a b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (context52bp12.drop 7).take 9 = ["כי", "מיבעיא", "לן", "בשאיני", "טועם", "דוקא", "או", "לאו", "דוקא"] ∧
     (context52bp14.drop 2).take 3 = ["וכבר", "יצא", "מהן:"] ∧
     (words.drop 71).take 12 = ["איידי", "דלא", "נסיב", "ברישא", "יוצא", "מהן", "לא", "נסיב", "נמי", "בסיפא", "יוצא", "מהן"]) ∧
    ((mentioned true true a, mentioned false false b) = (mentioned true true (!a), mentioned false false (!b))) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WineTasteAndExpressedJuice
