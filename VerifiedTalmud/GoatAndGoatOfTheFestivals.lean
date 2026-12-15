import VerifiedTalmud.Catalog
/-! 9b:11–12. The first flag marks awareness before the sin, the second awareness after it. They atone only where there was awareness neither at the start nor at the end. As Rabbi Ḥama son of Rabbi Ḥanina says: “goat” and “goat” compare the Festival goats to the New Moon goats. With awareness at the start (first flag true) they do not atone. -/
namespace Talmud.GoatAndGoatOfTheFestivals
open Catalog

def paragraph11 : List String := ["אשכחן", "שעירי", "ראשי", "חדשים", "דמכפרי", "על", "טהור", "שאכל", "את", "הטמא", "שעירי", "רגלים", "דמכפרי", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "מנלן"]
def paragraph12 : List String := ["כדאמר", "ר'", "חמא", "ברבי", "חנינא", "שעיר", "ושעיר", "ה\"נ", "שעיר", "ושעיר"]

def words : List String := paragraph11 ++ paragraph12
abbrev festivalGoatAtones (awareBefore awareAfter : Bool) : Bool := !awareBefore && !awareAfter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 23).take 4 = ["ר'", "חמא", "ברבי", "חנינא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 10).take 12 = ["שעירי", "רגלים", "דמכפרי", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "מנלן"]) ∧
    (festivalGoatAtones false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 27).take 2 = ["שעיר", "ושעיר"]) ∧
    (festivalGoatAtones true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GoatAndGoatOfTheFestivals
