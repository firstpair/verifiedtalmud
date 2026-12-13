import VerifiedTalmud.Catalog
/-! 3a:11. Count Hebrew letters, excluding spaces, in the two quoted expressions. -/
namespace Talmud.PuritySpellingCounts
open Catalog

def words : List String := ["רב", "פפא", "אמר", "תשע", "שנאמר", "(דברים", "כג,", "יא)", "כי", "יהיה", "בך", "איש", "אשר", "לא", "יהיה", "טהור", "מקרה", "לילה", "רבינא", "אמר", "עשר", "וי\"ו", "דטהור", "רב", "אחא", "בר", "יעקב", "אמר", "שש", "עשרה", "שנאמר", "(שמואל", "א", "כ,", "כו)", "כי", "אמר", "מקרה", "הוא", "בלתי", "טהור", "הוא", "כי", "לא", "טהור"]

def phrase (p : Person) :=
  if p = «rav-pappa» then (words.drop 12).take 3 ++ ["טהר"]
  else if p = «ravina-(i)» then (words.drop 12).take 4
  else if p = «rav-aha-b-yaakov» then words.drop 39 else []
def letters (p : Person) := ((phrase p).map String.length).sum
def extra (p : Person) := letters p - "טמא".length
theorem lengths : letters «rav-pappa» = 12 ∧ letters «ravina-(i)» = 13 ∧ letters «rav-aha-b-yaakov» = 19 ∧ "טמא".length = 3 := by decide
theorem counts : extra «rav-pappa» = 9 ∧ extra «ravina-(i)» = 10 ∧ extra «rav-aha-b-yaakov» = 16 := by decide
theorem vav : (phrase «rav-pappa»).take 3 = (phrase «ravina-(i)»).take 3 ∧
    (phrase «rav-pappa»).getLast? = some "טהר" ∧ (phrase «ravina-(i)»).getLast? = some "טהור" ∧
    extra «rav-pappa» + 1 = extra «ravina-(i)» := by decide
theorem unique (p : Person) : extra p = 16 ↔ p = «rav-aha-b-yaakov» := by
  by_cases a : p = «rav-pappa»
  · subst p; decide
  by_cases b : p = «ravina-(i)»
  · subst p; decide
  by_cases c : p = «rav-aha-b-yaakov»
  · subst p; decide
  simp [extra,letters,phrase,a,b,c]

end Talmud.PuritySpellingCounts
