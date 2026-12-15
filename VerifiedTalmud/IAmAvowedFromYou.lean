import VerifiedTalmud.Catalog
/-! 5a:8–9. The first flag marks the words “that which I eat of yours” or “that which I taste of yours”, the second the bare words “I am avowed from you”. The Gemara proposes that Shmuel would limit the first to eating. The flags are as before. As Shmuel’s statement is finally reported, “I am avowed from you” alone means “I am not speaking with you”, and does not forbid eating. -/
namespace Talmud.IAmAvowedFromYou
open Catalog

def paragraph8 : List String := ["אי", "הכי", "לימא", "שמואל", "הכי", "ואם", "לא", "אמר", "אלא", "שאני", "אוכל", "לך", "ושאני", "טועם", "לך", "אין", "אסור", "אלא", "באכילה"]
def paragraph9 : List String := ["אלא", "הכי", "איתמר", "טעמא", "דאמר", "שאני", "אוכל", "לך", "ושאני", "טועם", "לך", "הוא", "דאסור", "אבל", "אמר", "מודרני", "הימך", "לא", "משמע", "דאמר", "אסור", "מאי", "טעמא", "מודר", "אני", "ממך", "לא", "משתעינא", "בהדך", "משמע", "מופרשני", "ממך", "דלא", "עבידנא", "עמך", "משא", "ומתן", "משמע", "מרוחקני", "ממך", "דלא", "קאימנא", "בד'", "אמות", "דילך", "משמע"]

def words : List String := paragraph8 ++ paragraph9
abbrev prohibition (saidEatOrTaste saidOnlyAvowed : Bool) : String := if saidEatOrTaste then "eating" else if saidOnlyAvowed then "not speaking" else "unspecified"

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 14 = ["ואם", "לא", "אמר", "אלא", "שאני", "אוכל", "לך", "ושאני", "טועם", "לך", "אין", "אסור", "אלא", "באכילה"]) ∧
    (prohibition true a = "eating") := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 42).take 7 = ["מודר", "אני", "ממך", "לא", "משתעינא", "בהדך", "משמע"]) ∧
    (prohibition false true = "not speaking" ∧ prohibition false true ≠ prohibition true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IAmAvowedFromYou
