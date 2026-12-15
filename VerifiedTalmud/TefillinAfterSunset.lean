import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:6–8. The first flag says the view is Rabbi Yoḥanan’s, the second that “observe” stands with a positive command. For Rabbi Elazar “observe” in a positive command is a positive command, so it is no prohibition. Both accept Rabbi Avin in the name of Rabbi Il’a that “observe” with “lest” or “not” is a prohibition; Rabbi Yoḥanan holds that “observe” with a positive command is a prohibition too. -/
namespace Talmud.TefillinAfterSunset
open Catalog

def paragraph6 : List String := ["אמר", "ר'", "אלעזר", "כל", "המניח", "תפילין", "אחר", "שקיעת", "החמה", "עובר", "בעשה", "ור'", "יוחנן", "אמר", "עובר", "בלאו", "לימא", "בר'", "אבין", "אמר", "ר'", "אילעא", "קא", "מיפלגי", "דאמר", "ר'", "אבין", "אמר", "ר'", "אילעא", "כל", "מקום", "שנאמר", "השמר", "פן", "ואל", "אינו", "אלא", "לא", "תעשה"]
def paragraph7 : List String := ["דמר", "אית", "ליה", "דר'", "אבין", "ומר", "לית", "ליה", "דר'", "אבין"]
def paragraph8 : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "דרבי", "אבין", "אמר", "ר'", "אילעא", "והכא", "בהא", "קא", "מיפלגי", "מר", "סבר", "השמר", "דלאו", "לאו", "והשמר", "דעשה", "עשה", "ומר", "סבר", "השמר", "דעשה", "נמי", "לאו"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev isProhibition (yochanan positiveContext : Bool) : Bool := !positiveContext || yochanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["ור'", "יוחנן"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 20).take 3 = ["ר'", "אילעא", "קא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 3).take 8 = ["כל", "המניח", "תפילין", "אחר", "שקיעת", "החמה", "עובר", "בעשה"]) ∧
    (isProhibition false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p y : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 74).take 4 = ["השמר", "דעשה", "נמי", "לאו"]) ∧
    (isProhibition true p = true ∧ isProhibition y false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases y <;> decide

end Talmud.TefillinAfterSunset
