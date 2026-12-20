import VerifiedTalmud.Catalog
/-! 76b:1. Complete the preceding baraita’s sentence about entry into the sanctuary. Compare the possibility of intoxication from a Keilah fig with the liquid restriction needed for Rav Aḥa bar Yaakov’s argument. For the verse under discussion take the nazirite analogy to select wine. Given wine as a liquid, the proposed food counterexample can no longer witness the term. This does not reverse the liability in the baraita. -/
namespace Talmud.AnIntoxicantThatIsFood
open Catalog

def words : List String := ["(חייב)"]
def context76ap14 : List String := ["אלא", "אמר", "רב", "אחא", "בר", "יעקב", "מהכא", "(דברים", "יד,", "כו)", "ונתתה", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "בבקר", "ובצאן", "ביין", "ובשכר", "שכר", "שתיה", "הוא", "וקרייה", "רחמנא", "ואכלת"]
def context76ap15 : List String := ["ממאי", "ודילמא", "הכא", "נמי", "דאכליה", "על", "ידי", "אניגרון", "שכר", "כתב", "מידי", "דמשכר", "ודילמא", "דבילה", "קעילית", "דתניא", "אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב", "ונכנס", "למקדש"]
def context76bp2 : List String := ["אלא", "יליף", "שכר", "שכר", "מנזיר", "מה", "להלן", "יין", "אף", "כאן", "יין"]


def proposed (intoxicating liquid : Bool) := intoxicating && liquid

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((context76ap14.drop 2).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem entryAfterEating (intox liquid : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (context76ap15.drop 16).take 8 = ["אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב", "ונכנס", "למקדש"] ∧
     (words.drop 0).take 1 = ["(חייב)"]) ∧
    (intox ≠ proposed intox liquid ↔ intox = true ∧ liquid = false) := by
  refine ⟨by decide, ?_⟩
  cases intox <;> cases liquid <;> decide

theorem separateAnalogy (wine liquid : Bool) :
    ((context76bp2.drop 1).take 4 = ["יליף", "שכר", "שכר", "מנזיר"] ∧
     (words.drop 0).take 1 = ["(חייב)"]) ∧
    ((wine = true → liquid = true) → ¬ (wine = true ∧ proposed true liquid = false)) := by
  refine ⟨by decide, ?_⟩
  cases wine <;> cases liquid <;> decide

end Talmud.AnIntoxicantThatIsFood
