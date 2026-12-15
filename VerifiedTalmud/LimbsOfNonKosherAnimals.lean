import VerifiedTalmud.Catalog
/-! 102a:1–2. The first flag is the Rabbis’ view, the second that the animal’s flesh is permitted. For Rabbi Yehuda and Rabbi Elazar every animal whose blood is forbidden is included. Rabbi Elazar is taken to be the Tanna Rabbi Elazar ben Shammua. Only an animal whose flesh is permitted is included in the prohibition. -/
namespace Talmud.LimbsOfNonKosherAnimals
open Catalog

def paragraph1 : List String := ["(דברים", "יב,", "כג)", "לא", "תאכל", "הנפש", "עם", "הבשר", "ר'", "יהודה", "ור'", "אלעזר", "סברי", "כל", "שאתה", "מצווה", "על", "דמו", "אתה", "מצווה", "על", "אבריו", "והני", "טמאין", "נמי", "הואיל", "ואתה", "מצווה", "על", "דמן", "אתה", "מצווה", "על", "אברין"]
def paragraph2 : List String := ["ורבנן", "סברי", "לא", "תאכל", "הנפש", "עם", "הבשר", "אלא", "בשר", "לחודיה", "כל", "שבשרו", "מותר", "אתה", "מצווה", "על", "אבריו", "וכל", "שאין", "בשרו", "מותר", "אי", "אתה", "מצווה", "על", "אבריו"]

def words : List String := paragraph1 ++ paragraph2
abbrev limbBanned (rabbisView fleshPermitted : Bool) : Bool := if rabbisView then fleshPermitted else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 10).take 2 = ["ור'", "אלעזר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 13).take 9 = ["כל", "שאתה", "מצווה", "על", "דמו", "אתה", "מצווה", "על", "אבריו"]) ∧
    (limbBanned false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 44).take 7 = ["כל", "שבשרו", "מותר", "אתה", "מצווה", "על", "אבריו"]) ∧
    (limbBanned true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LimbsOfNonKosherAnimals
