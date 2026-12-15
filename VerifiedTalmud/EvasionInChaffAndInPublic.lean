import VerifiedTalmud.Catalog
/-! 67b:2–3. First flag: the grain is brought in its chaff; second: it is fed to his animals. First flag: the evasion is done in public; second: it is easy to evade. Evading teruma is public and degrading, so people avoid it; kneading in private needs a decree. -/
namespace Talmud.EvasionInChaffAndInPublic
open Catalog

def paragraph2 : List String := ["תרומה", "נמי", "אפשר", "דעביד", "לה", "כדר'", "אושעיא", "דאמר", "רבי", "אושעיא", "מערים", "אדם", "על", "תבואתו", "ומכניסה", "במוץ", "שלה", "כדי", "שתהא", "בהמתו", "אוכלת", "ופטורה", "מן", "המעשר", "אי", "נמי", "דעייל", "לה", "דרך", "גגות", "ודרך", "קרפיפות"]
def paragraph3 : List String := ["התם", "בפרהסיא", "זילא", "ביה", "מילתא", "הכא", "בצינעא", "לא", "זילא", "ביה", "מילתא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev tithable (inChaff forAnimals : Bool) : Bool := !(inChaff && forAnimals)
abbrev decreed (inPublic easyEvasion : Bool) : Bool := easyEvasion && !inPublic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 1 = ["אושעיא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 7 = ["מערים", "אדם", "על", "תבואתו", "ומכניסה", "במוץ", "שלה"]) ∧
    (tithable true true = false ∧ tithable false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 32).take 5 = ["התם", "בפרהסיא", "זילא", "ביה", "מילתא"]) ∧
    (decreed true true = false ∧ decreed false true = true ∧ decreed p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.EvasionInChaffAndInPublic
