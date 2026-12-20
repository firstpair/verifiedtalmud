import VerifiedTalmud.Catalog
/-! 9b:16, 9b:17–18. In the stated handover cases the handling is causally decisive for the flame, whereas the loose ox or open pit already presents its own risk. Compare that factor alone. Use two features of this comparison, movement to cause harm and being dangerous from the start. The contrast concerns the cases in the baraita. -/
namespace Talmud.TheOxThePitAndTheHandlersAct
open Catalog

def paragraph16 : List String := ["התם", "צבתא", "דחרש", "קא", "גרים", "הכא", "לא", "צבתא", "דחרש", "קא", "גרים"]
def paragraph17 : List String := ["ת\"ר", "חומר", "בשור", "מבבור", "חומר", "בבור", "מבשור"]
def paragraph18 : List String := ["חומר", "בשור", "מבבור", "שהשור", "משלם", "את", "הכופר", "וחייב", "בשלשים", "של", "עבד", "נגמר", "דינו", "אסור", "בהנאה", "ודרכו", "לילך", "ולהזיק", "מה", "שאין", "כן", "בבור", "חומר", "בבור", "מבשור", "שהבור", "תחילת", "עשייתו", "לנזק", "ומועד", "מתחילתו", "מה", "שאין", "כן", "בשור"]
def context9bp15 : List String := ["ולר'", "יוחנן", "דאמר", "אפילו", "מסר", "לו", "שלהבת", "נמי", "פטור", "דכוותה", "הכא", "בשור", "מותר", "ובור", "מגולה", "מ\"ש", "הכא", "ומ\"ש", "הכא"]
def context9bp14 : List String := ["שור", "דרכיה", "לנתוקי", "בור", "דרכיה", "לנתורי", "גחלת", "כמה", "דשביק", "לה", "מעמיא", "עמיא", "ואזלא"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18

def independentRisk (needsHandling : Bool) := !needsHandling
def profile (ox : Bool) := (ox, !ox)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context9bp15.drop 1).take 6 = ["יוחנן", "דאמר", "אפילו", "מסר", "לו", "שלהבת"]) else
  false

theorem intervention (needs : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context9bp14.drop 0).take 3 = ["שור", "דרכיה", "לנתוקי"] ∧
     (words.drop 0).take 11 = ["התם", "צבתא", "דחרש", "קא", "גרים", "הכא", "לא", "צבתא", "דחרש", "קא", "גרים"]) ∧
    ((independentRisk needs = true ↔ needs = false) ∧ independentRisk false ≠ independentRisk true) := by
  refine ⟨by decide, ?_⟩
  cases needs <;> decide

theorem incomparable (ox : Bool) :
    ((words.drop 12).take 6 = ["חומר", "בשור", "מבבור", "חומר", "בבור", "מבשור"] ∧
     (words.drop 33).take 7 = ["ודרכו", "לילך", "ולהזיק", "מה", "שאין", "כן", "בבור"] ∧
     (words.drop 43).take 6 = ["שהבור", "תחילת", "עשייתו", "לנזק", "ומועד", "מתחילתו"]) ∧
    ((profile ox).1 ≠ (profile ox).2 ∧ profile ox ≠ profile (!ox) ∧ profile ox ≠ (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases ox <;> decide

end Talmud.TheOxThePitAndTheHandlersAct
