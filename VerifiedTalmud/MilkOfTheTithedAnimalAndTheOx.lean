import VerifiedTalmud.Catalog
/-! 13a:10–12. The flags mark milk of a tithed animal and milk of a sacrificial animal. As one misuses all of a firstborn, the analogy of passing covers tithed milk, and that of its mother covers sacrificial milk. The flag marks consecrated produce. Do not muzzle the ox applies to the owner’s own threshing, not the Temple’s. -/
namespace Talmud.MilkOfTheTithedAnimalAndTheOx
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אחדבוי", "בר", "אמי", "אתיא", "העברה", "העברה", "מבכור", "מה", "בכור", "מועלין", "בו", "אף", "חלב", "המעושרת", "מועלין", "בו"]
def paragraph11 : List String := ["חלב", "המוקדש", "נמי", "אתיא", "אמו", "אמו", "מבכור"]
def paragraph12 : List String := ["הפועלין", "לא", "יאכלו", "כו'", "מאי", "טעמא", "אמר", "רב", "אחדבוי", "בר", "אמי", "דאמר", "קרא", "(דברים", "כה,", "ד)", "לא", "תחסום", "שור", "בדישו", "דישו", "שלך", "ולא", "דישו", "של", "הקדש"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev misusable (tithedMilk sacredMilk : Bool) : Bool := tithedMilk || sacredMilk
abbrev mayEat (consecrated : Bool) : Bool := !consecrated

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 1).take 4 = ["רב", "אחדבוי", "בר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 5).take 4 = ["אתיא", "העברה", "העברה", "מבכור"]) ∧
    (misusable true false = true ∧ misusable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     (words.drop 45).take 6 = ["דישו", "שלך", "ולא", "דישו", "של", "הקדש"]) ∧
    (mayEat true = false ∧ mayEat false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MilkOfTheTithedAnimalAndTheOx
