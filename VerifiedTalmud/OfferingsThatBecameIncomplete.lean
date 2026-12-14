import VerifiedTalmud.Catalog
/-! 108b:12–13. The first flag marks offerings fit to be burned inside, the second the first version. Agreement on the first version is on offerings fit for inside; on the second version it is on those burned outside. Then all agree that offerings burned outside, become incomplete and offered outside, are exempt. -/
namespace Talmud.OfferingsThatBecameIncomplete
open Catalog

def paragraph12 : List String := ["ופליגא", "דעולא", "דאמר", "עולא", "הכל", "מודים", "במוקטרי", "פנים", "שחסרו", "והעלו", "בחוץ", "שחייב", "לא", "נחלקו", "אלא", "במוקטרי", "בחוץ", "שחסרו", "והעלו", "בחוץ", "דמר", "סבר", "פטור", "ומ\"ס", "חייב"]
def paragraph13 : List String := ["איכא", "דאמרי", "אמר", "עולא", "הכל", "מודים", "במוקטרי", "חוץ", "שחסרו", "והעלו", "בחוץ", "שהוא", "פטור", "לא", "נחלקו", "אלא", "במוקטרי", "פנים", "שחסרו", "והעלו", "בחוץ", "דמ\"ס", "פטור", "ומ\"ס", "חייב"]

def words : List String := paragraph12 ++ paragraph13
abbrev agreed (fitInside firstVersion : Bool) := (fitInside && firstVersion) || (!fitInside && !firstVersion)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 3 = ["דאמר", "עולא", "הכל"]) else
  false

theorem textualCase (f v : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 4).take 8 = ["הכל", "מודים", "במוקטרי", "פנים", "שחסרו", "והעלו", "בחוץ", "שחייב"]) ∧
    (agreed f true = f ∧ (agreed f v = true ↔ f = v)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases v <;> decide

theorem consequence (f : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 29).take 9 = ["הכל", "מודים", "במוקטרי", "חוץ", "שחסרו", "והעלו", "בחוץ", "שהוא", "פטור"]) ∧
    (agreed f false = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OfferingsThatBecameIncomplete
