import VerifiedTalmud.Catalog
/-! 28b:9–11. The first flag marks an animal set aside as a sin offering, the second that the son canceled the vow. That sin offering must die; the burnt offering is offered as such. The first flag marks the father, the second a received halakha for naziriteship. Rabbi Yoḥanan says it is a received halakha for the father alone; Rabbi Yose son of Rabbi Ḥanina gives another reason. -/
namespace Talmud.FatherMakesHisSonANazirite
open Catalog

def paragraph9 : List String := ["היתה", "לו", "בהמה", "מופרשת", "החטאת", "תמות", "והעולה", "תקרב", "עולה", "ושלמים", "יקרבו", "שלמים", "ונאכלין", "ליום", "אחד", "ואינן", "טעונין", "לחם"]
def paragraph10 : List String := ["היו", "לו", "מעות", "סתומין", "יפלו", "לנדבה", "מעות", "מפורשים", "דמי", "חטאת", "ילכו", "לים", "המלח", "לא", "נהנין", "ולא", "מועלין", "דמי", "עולה", "יביאו", "עולה", "ומועלין", "בהן", "דמי", "שלמים", "יביאו", "שלמים", "ונאכלין", "ליום", "אחד", "ואינן", "טעונין", "לחם:"]
def paragraph11 : List String := ["גמ׳", "איש", "אין", "אבל", "אשה", "לא", "מאי", "טעמא", "ר'", "יוחנן", "אמר", "הלכה", "היא", "בנזיר", "ורבי", "יוסי", "ברבי", "חנינא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev sinOfferingDies (separated sonCanceled : Bool) : Bool := separated && sonCanceled
abbrev mayVowSon (father halakhaForNazirite : Bool) : Bool := father && halakhaForNazirite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 65).take 4 = ["ורבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 4).take 5 = ["החטאת", "תמות", "והעולה", "תקרב", "עולה"]) ∧
    (sinOfferingDies s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 59).take 6 = ["ר'", "יוחנן", "אמר", "הלכה", "היא", "בנזיר"]) ∧
    (mayVowSon true h = h ∧ mayVowSon false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FatherMakesHisSonANazirite
