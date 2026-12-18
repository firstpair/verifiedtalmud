import VerifiedTalmud.Catalog
/-! 99a:10–11. Take a priest eligible to serve in the communal case. Vary present eligibility to eat, keeping other qualifications fixed. The High Priest in mourning can serve yet receives no share for later. Only the eating test fits that observation among the two proposed rules. -/
namespace Talmud.ServiceWithoutAPriestlyShare
open Catalog

def paragraph10 : List String := ["בעי", "רב", "אושעיא", "טמא", "בקרבנות", "ציבור", "מהו", "שיחלקו", "לו", "מי", "אמרינן", "המחטא", "אמר", "רחמנא", "והאי", "נמי", "מחטא", "הוא", "או", "דלמא", "ראוי", "לאכילה", "חולק", "שאין", "ראוי", "לאכילה", "אינו", "חולק"]
def paragraph11 : List String := ["אמר", "רבינא", "ת\"ש", "כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "ואינו", "חולק", "לאכול", "לערב", "ש\"מ", "ראוי", "לאכילה", "בעינן", "ש\"מ:"]

def words : List String := paragraph10 ++ paragraph11
abbrev share1346 (byEating serves eats : Bool) := if byEating then eats else serves

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 2 = ["רב", "אושעיא"]) else
  if p = «ravina-(i)» then decide ((words.drop 29).take 1 = ["רבינא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 6 = ["טמא", "בקרבנות", "ציבור", "מהו", "שיחלקו", "לו"] ∧
     (words.drop 20).take 3 = ["ראוי", "לאכילה", "חולק"]) ∧
    (share1346 false true e ≠ share1346 true true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (mode : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 31).take 10 = ["כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "ואינו", "חולק", "לאכול", "לערב"] ∧
     (words.drop 42).take 3 = ["ראוי", "לאכילה", "בעינן"]) ∧
    (share1346 mode true false = false ↔ mode = true) := by
  refine ⟨by decide, ?_⟩
  cases mode <;> decide

end Talmud.ServiceWithoutAPriestlyShare
